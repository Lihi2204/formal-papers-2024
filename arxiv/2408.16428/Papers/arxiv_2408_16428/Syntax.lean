module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Leonardo Pacheco, "Collapsing Constructive
   and Intuitionistic Modal Logics", arXiv:2408.16428 (v1), https://arxiv.org/abs/2408.16428v1.
   Original paper copyright (c) 2024 Leonardo Pacheco, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties
   (Section 5, Disclaimer of Warranties and Limitation of Liability).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original author or licensors is implied. See
   Papers/arxiv_2408_16428/README.md.
-/


public import PaperLib.Logic.Intuitionistic.Lindenbaum

/-!
# Bimodal Syntax, Intuitionistic Tautologies, and Modal Axiom Schemas

Bimodal syntax, substitution, modal preimages `X^□` and `X^◇`, intuitionistic tautology bridge
via `IntFormula` / `IntProvable`, and modal axiom instances and schemas for Leonardo Pacheco,
*Collapsing Constructive and Intuitionistic Modal Logics* (`arXiv:2408.16428v1`,
`collapsing-c-and-i.tex`), universe-polymorphically over
`P : Type u`.

## Main declarations

- `Arxiv240816428.BimodalFormula`, `Arxiv240816428.BimodalFormula.neg`,
  `Arxiv240816428.BimodalFormula.top`, `Arxiv240816428.BimodalFormula.biimp`,
  `Arxiv240816428.BimodalFormula.conjList`, `Arxiv240816428.BimodalFormula.disjList`,
  `Arxiv240816428.BimodalFormula.map`, `Arxiv240816428.BimodalFormula.bind`,
  `Arxiv240816428.BimodalFormula.boxPreimage`, `Arxiv240816428.BimodalFormula.diaPreimage`: bimodal
  syntax (`□`, `◇`), derived connectives, substitution, and preimages `X^□`, `X^◇`.
- `Arxiv240816428.embedBimodal`, `Arxiv240816428.BimodalFormula.intTautologies`,
  `Arxiv240816428.BimodalFormula.embedBimodal_mem_intTautologies`,
  `Arxiv240816428.BimodalFormula.intTautologies_subset_of_hilbertAxioms`: intuitionistic
  tautology bridge.
- `Arxiv240816428.BimodalFormula.kBoxAx`, `Arxiv240816428.BimodalFormula.kDiaAx`,
  `Arxiv240816428.BimodalFormula.fsAx`, `Arxiv240816428.BimodalFormula.dpAx`,
  `Arxiv240816428.BimodalFormula.nAx`, `Arxiv240816428.BimodalFormula.bBoxAx`,
  `Arxiv240816428.BimodalFormula.bDiaAx`, `Arxiv240816428.BimodalFormula.fourBoxAx`,
  `Arxiv240816428.BimodalFormula.fourTransBoxAx`, `Arxiv240816428.BimodalFormula.fourDiaAx`,
  `Arxiv240816428.BimodalFormula.fiveBoxAx`, `Arxiv240816428.BimodalFormula.fiveDiaAx`,
  `Arxiv240816428.BimodalFormula.tBoxAx`, `Arxiv240816428.BimodalFormula.tDiaAx`,
  `Arxiv240816428.BimodalFormula.dAx`: modal axiom constructors and `*Schema` sets.

## Source correspondence

- Section 2 (`\label{sec::preliminaries}`, lines 101–134): `BimodalFormula`, `intTautologies`,
  and schemas `K_□`, `K_◇`, `FS`, `DP`, `N`, `B_□`, `B_◇`.
- Section 3.2 (line 414): `boxPreimage`, `diaPreimage`.
- Section 4 (`\label{sec::conclusion}`, lines 642–648): axiom constructors `4_□`..`D` and
  `fourTransBoxAx`.

## Formalization Notes

None.
-/

@[expose] public section

universe u v w

namespace Arxiv240816428

/-! ### Bimodal Syntax, Derived Connectives, Substitution, and Modal Preimages -/

/-- Bimodal formulas over propositional variables `P : Type u` with primitive falsum `bot`,
conjunction `and`, disjunction `or`, implication `imp`, necessity `box` (`□`), and possibility
`dia` (`◇`). -/
inductive BimodalFormula (P : Type u) : Type u where
  /-- Atomic propositional symbol `p : P`. -/
  | var (p : P) : BimodalFormula P
  /-- Syntactic falsum constant `⊥`. -/
  | bot : BimodalFormula P
  /-- Binary conjunction `φ ∧ ψ`. -/
  | and (φ ψ : BimodalFormula P) : BimodalFormula P
  /-- Binary disjunction `φ ∨ ψ`. -/
  | or (φ ψ : BimodalFormula P) : BimodalFormula P
  /-- Binary intuitionistic implication `φ → ψ`. -/
  | imp (φ ψ : BimodalFormula P) : BimodalFormula P
  /-- Necessity modality `□φ`. -/
  | box (φ : BimodalFormula P) : BimodalFormula P
  /-- Possibility modality `◇φ`. -/
  | dia (φ : BimodalFormula P) : BimodalFormula P
  deriving DecidableEq

namespace BimodalFormula
section Syntax
variable {P : Type u} {Q : Type v} {R : Type w}

/-- Syntactic negation `¬φ := φ → ⊥`. -/
def neg (φ : BimodalFormula P) : BimodalFormula P := φ.imp .bot
lemma neg_def (φ : BimodalFormula P) : φ.neg = φ.imp .bot := rfl
@[simp, grind =] lemma neg_inj {φ ψ : BimodalFormula P} : φ.neg = ψ.neg ↔ φ = ψ :=
  ⟨fun h ↦ (imp.inj h).1, congrArg neg⟩
/-- Syntactic verum `⊤ := ⊥ → ⊥`. -/
def top : BimodalFormula P := BimodalFormula.bot.imp .bot
lemma top_def : (top : BimodalFormula P) = bot.imp bot := rfl
/-- Syntactic bi-implication `φ ↔ ψ := (φ → ψ) ∧ (ψ → φ)`. -/
def biimp (φ ψ : BimodalFormula P) : BimodalFormula P := (φ.imp ψ).and (ψ.imp φ)
lemma biimp_def (φ ψ : BimodalFormula P) : φ.biimp ψ = (φ.imp ψ).and (ψ.imp φ) := rfl
/-- `BimodalFormula P` is canonically inhabited by `bot`. -/
instance instInhabited : Inhabited (BimodalFormula P) := ⟨bot⟩
/-- Falsum `bot` and verum `top` are syntactically distinct formulas. -/
theorem bot_ne_top : (bot : BimodalFormula P) ≠ top := nofun
/-- Every bimodal formula type `BimodalFormula P` is nontrivial (`bot ≠ top`). -/
instance instNontrivial : Nontrivial (BimodalFormula P) := ⟨⟨bot, top, bot_ne_top⟩⟩
/-- Right-nested conjunction of a finite list of bimodal formulas (`[] ↦ ⊤`). -/
def conjList : List (BimodalFormula P) → BimodalFormula P
  | [] => top | φ :: l => φ.and (conjList l)
lemma conjList_def (l : List (BimodalFormula P)) :
    conjList l = match l with | [] => top | φ :: rest => φ.and (conjList rest) := by
  cases l <;> rfl
@[simp, grind =] lemma conjList_nil : (conjList [] : BimodalFormula P) = top := rfl
@[simp, grind =] lemma conjList_cons (φ : BimodalFormula P) (l : List (BimodalFormula P)) :
    conjList (φ :: l) = φ.and (conjList l) := rfl
/-- Right-nested disjunction of a finite list of bimodal formulas (`[] ↦ ⊥`). -/
def disjList : List (BimodalFormula P) → BimodalFormula P
  | [] => bot | φ :: l => φ.or (disjList l)
lemma disjList_def (l : List (BimodalFormula P)) :
    disjList l = match l with | [] => bot | φ :: rest => φ.or (disjList rest) := by
  cases l <;> rfl
@[simp, grind =] lemma disjList_nil : (disjList [] : BimodalFormula P) = bot := rfl
@[simp, grind =] lemma disjList_cons (φ : BimodalFormula P) (l : List (BimodalFormula P)) :
    disjList (φ :: l) = φ.or (disjList l) := rfl
/-- Functorial variable renaming `BimodalFormula P → BimodalFormula Q` along `f : P → Q`. -/
def map (f : P → Q) : BimodalFormula P → BimodalFormula Q
  | var p => var (f p) | bot => bot | and φ ψ => and (φ.map f) (ψ.map f)
  | or φ ψ => or (φ.map f) (ψ.map f) | imp φ ψ => imp (φ.map f) (ψ.map f)
  | box φ => box (φ.map f) | dia φ => dia (φ.map f)
@[simp, grind =] lemma map_var (f : P → Q) (p : P) : (var p).map f = var (f p) := rfl
@[simp, grind =] lemma map_bot (f : P → Q) : (bot : BimodalFormula P).map f = bot := rfl
@[simp, grind =] lemma map_and (f : P → Q) (φ ψ : BimodalFormula P) :
    (φ.and ψ).map f = (φ.map f).and (ψ.map f) := rfl
@[simp, grind =] lemma map_or (f : P → Q) (φ ψ : BimodalFormula P) :
    (φ.or ψ).map f = (φ.map f).or (ψ.map f) := rfl
@[simp, grind =] lemma map_imp (f : P → Q) (φ ψ : BimodalFormula P) :
    (φ.imp ψ).map f = (φ.map f).imp (ψ.map f) := rfl
@[simp, grind =] lemma map_box (f : P → Q) (φ : BimodalFormula P) :
    φ.box.map f = (φ.map f).box := rfl
@[simp, grind =] lemma map_dia (f : P → Q) (φ : BimodalFormula P) :
    φ.dia.map f = (φ.map f).dia := rfl
@[simp, grind =] lemma map_neg (f : P → Q) (φ : BimodalFormula P) :
    φ.neg.map f = (φ.map f).neg := rfl
@[simp, grind =] lemma map_top (f : P → Q) : (top : BimodalFormula P).map f = top := rfl
@[simp, grind =] lemma map_biimp (f : P → Q) (φ ψ : BimodalFormula P) :
    (φ.biimp ψ).map f = (φ.map f).biimp (ψ.map f) := rfl
@[simp, grind =] lemma map_conjList (f : P → Q) (l : List (BimodalFormula P)) :
    (conjList l).map f = conjList (l.map (map f)) := by induction l <;> simp [*]
@[simp, grind =] lemma map_disjList (f : P → Q) (l : List (BimodalFormula P)) :
    (disjList l).map f = disjList (l.map (map f)) := by induction l <;> simp [*]
/-- Renaming propositional variables along `id` fixes every bimodal formula. -/
@[simp, grind =] theorem map_id (φ : BimodalFormula P) : φ.map id = φ := by
  induction φ <;> simp [*]
/-- Variable renaming on `BimodalFormula` commutes with function composition. -/
@[simp, grind =] theorem map_comp (g : Q → R) (f : P → Q) (φ : BimodalFormula P) :
    φ.map (g ∘ f) = (φ.map f).map g := by induction φ <;> simp [*]
/-- Simultaneous formula substitution replacing each atomic variable `p : P` by `σ p`. -/
def bind (σ : P → BimodalFormula Q) : BimodalFormula P → BimodalFormula Q
  | var p => σ p | bot => bot | and φ ψ => and (φ.bind σ) (ψ.bind σ)
  | or φ ψ => or (φ.bind σ) (ψ.bind σ) | imp φ ψ => imp (φ.bind σ) (ψ.bind σ)
  | box φ => box (φ.bind σ) | dia φ => dia (φ.bind σ)
@[simp, grind =] lemma bind_var (σ : P → BimodalFormula Q) (p : P) : (var p).bind σ = σ p := rfl
@[simp, grind =] lemma bind_bot (σ : P → BimodalFormula Q) :
    (bot : BimodalFormula P).bind σ = bot := rfl
@[simp, grind =] lemma bind_and (σ : P → BimodalFormula Q) (φ ψ : BimodalFormula P) :
    (φ.and ψ).bind σ = (φ.bind σ).and (ψ.bind σ) := rfl
@[simp, grind =] lemma bind_or (σ : P → BimodalFormula Q) (φ ψ : BimodalFormula P) :
    (φ.or ψ).bind σ = (φ.bind σ).or (ψ.bind σ) := rfl
@[simp, grind =] lemma bind_imp (σ : P → BimodalFormula Q) (φ ψ : BimodalFormula P) :
    (φ.imp ψ).bind σ = (φ.bind σ).imp (ψ.bind σ) := rfl
@[simp, grind =] lemma bind_box (σ : P → BimodalFormula Q) (φ : BimodalFormula P) :
    φ.box.bind σ = (φ.bind σ).box := rfl
@[simp, grind =] lemma bind_dia (σ : P → BimodalFormula Q) (φ : BimodalFormula P) :
    φ.dia.bind σ = (φ.bind σ).dia := rfl
@[simp, grind =] lemma bind_neg (σ : P → BimodalFormula Q) (φ : BimodalFormula P) :
    φ.neg.bind σ = (φ.bind σ).neg := rfl
@[simp, grind =] lemma bind_top (σ : P → BimodalFormula Q) :
    (top : BimodalFormula P).bind σ = top := rfl
@[simp, grind =] lemma bind_biimp (σ : P → BimodalFormula Q) (φ ψ : BimodalFormula P) :
    (φ.biimp ψ).bind σ = (φ.bind σ).biimp (ψ.bind σ) := rfl
@[simp, grind =] lemma bind_conjList (σ : P → BimodalFormula Q) (l : List (BimodalFormula P)) :
    (conjList l).bind σ = conjList (l.map (bind σ)) := by induction l <;> simp [*]
@[simp, grind =] lemma bind_disjList (σ : P → BimodalFormula Q) (l : List (BimodalFormula P)) :
    (disjList l).bind σ = disjList (l.map (bind σ)) := by induction l <;> simp [*]
/-- Right monadic identity for simultaneous substitution on `BimodalFormula`. -/
@[simp, grind =] theorem bind_pure (φ : BimodalFormula P) : φ.bind var = φ := by
  induction φ <;> simp [*]
/-- Associativity of simultaneous substitution on `BimodalFormula`. -/
@[simp, grind =] theorem bind_bind (τ : Q → BimodalFormula R) (σ : P → BimodalFormula Q)
    (φ : BimodalFormula P) : (φ.bind σ).bind τ = φ.bind (fun p ↦ (σ p).bind τ) := by
  induction φ <;> simp [*]
/-- Variable renaming `φ.map f` coincides with simultaneous substitution along `var ∘ f`. -/
theorem map_eq_bind (f : P → Q) (φ : BimodalFormula P) : φ.map f = φ.bind (var ∘ f) := by
  induction φ <;> simp [*]
/-- Necessity preimage `X^□ := {φ | □φ ∈ X}` of a set of bimodal formulas. -/
def boxPreimage (X : Set (BimodalFormula P)) : Set (BimodalFormula P) := {φ | φ.box ∈ X}
lemma boxPreimage_def (X : Set (BimodalFormula P)) : boxPreimage X = {φ | φ.box ∈ X} := rfl
@[simp, grind =] lemma mem_boxPreimage_iff {X : Set (BimodalFormula P)} {φ : BimodalFormula P} :
    φ ∈ boxPreimage X ↔ φ.box ∈ X := Iff.rfl
/-- Monotonicity of `boxPreimage` (`X ⊆ Y → X^□ ⊆ Y^□`). -/
theorem boxPreimage_mono {X Y : Set (BimodalFormula P)} (h : X ⊆ Y) :
    boxPreimage X ⊆ boxPreimage Y := fun _ hφ ↦ h hφ
/-- Possibility preimage `X^◇ := {φ | ◇φ ∈ X}` of a set of bimodal formulas. -/
def diaPreimage (X : Set (BimodalFormula P)) : Set (BimodalFormula P) := {φ | φ.dia ∈ X}
lemma diaPreimage_def (X : Set (BimodalFormula P)) : diaPreimage X = {φ | φ.dia ∈ X} := rfl
@[simp, grind =] lemma mem_diaPreimage_iff {X : Set (BimodalFormula P)} {φ : BimodalFormula P} :
    φ ∈ diaPreimage X ↔ φ.dia ∈ X := Iff.rfl
/-- Monotonicity of `diaPreimage` (`X ⊆ Y → X^◇ ⊆ Y^◇`). -/
theorem diaPreimage_mono {X Y : Set (BimodalFormula P)} (h : X ⊆ Y) :
    diaPreimage X ⊆ diaPreimage Y := fun _ hφ ↦ h hφ

end Syntax
end BimodalFormula

/-! ### Intuitionistic Formula Embedding and Intuitionistic Tautologies -/

section EmbedBimodal
variable {P : Type u} {Q : Type v} {R : Type w}

/-- Embed an intuitionistic propositional formula `τ : IntFormula Q` into `BimodalFormula P`
by substituting `σ q : BimodalFormula P` for each propositional atom `q : Q`. -/
def embedBimodal (σ : Q → BimodalFormula P) : IntFormula Q → BimodalFormula P
  | .var q => σ q | .bot => .bot | .and φ ψ => (embedBimodal σ φ).and (embedBimodal σ ψ)
  | .or φ ψ => (embedBimodal σ φ).or (embedBimodal σ ψ)
  | .imp φ ψ => (embedBimodal σ φ).imp (embedBimodal σ ψ)
@[simp, grind =] lemma embedBimodal_var (σ : Q → BimodalFormula P) (q : Q) :
    embedBimodal σ (.var q) = σ q := rfl
@[simp, grind =] lemma embedBimodal_bot (σ : Q → BimodalFormula P) :
    embedBimodal σ (.bot : IntFormula Q) = .bot := rfl
@[simp, grind =] lemma embedBimodal_and (σ : Q → BimodalFormula P) (φ ψ : IntFormula Q) :
    embedBimodal σ (φ.and ψ) = (embedBimodal σ φ).and (embedBimodal σ ψ) := rfl
@[simp, grind =] lemma embedBimodal_or (σ : Q → BimodalFormula P) (φ ψ : IntFormula Q) :
    embedBimodal σ (φ.or ψ) = (embedBimodal σ φ).or (embedBimodal σ ψ) := rfl
@[simp, grind =] lemma embedBimodal_imp (σ : Q → BimodalFormula P) (φ ψ : IntFormula Q) :
    embedBimodal σ (φ.imp ψ) = (embedBimodal σ φ).imp (embedBimodal σ ψ) := rfl
@[simp, grind =] lemma embedBimodal_top (σ : Q → BimodalFormula P) :
    embedBimodal σ (.top : IntFormula Q) = BimodalFormula.top := rfl
@[simp, grind =] lemma embedBimodal_neg (σ : Q → BimodalFormula P) (φ : IntFormula Q) :
    embedBimodal σ φ.neg = (embedBimodal σ φ).neg := rfl
@[simp, grind =] lemma embedBimodal_biimp (σ : Q → BimodalFormula P) (φ ψ : IntFormula Q) :
    embedBimodal σ (φ.biimp ψ) = (embedBimodal σ φ).biimp (embedBimodal σ ψ) := rfl
/-- Embedding `τ.map f` along `σ` equals embedding `τ` along `σ ∘ f`. -/
@[simp, grind =] theorem embedBimodal_map (f : R → Q) (σ : Q → BimodalFormula P)
    (τ : IntFormula R) : embedBimodal σ (τ.map f) = embedBimodal (σ ∘ f) τ := by
  induction τ <;> simp [*]
/-- Embedding `τ.bind ρ` along `σ` composes with `embedBimodal`. -/
@[simp, grind =] theorem embedBimodal_bind (ρ : R → IntFormula Q) (σ : Q → BimodalFormula P)
    (τ : IntFormula R) :
    embedBimodal σ (τ.bind ρ) = embedBimodal (fun r ↦ embedBimodal σ (ρ r)) τ := by
  induction τ <;> simp [*]
/-- Bimodal substitution after `embedBimodal` distributes into the substitution map. -/
@[simp, grind =] theorem bind_embedBimodal (σ : Q → BimodalFormula P) (ρ : P → BimodalFormula R)
    (τ : IntFormula Q) :
    (embedBimodal σ τ).bind ρ = embedBimodal (fun q ↦ (σ q).bind ρ) τ := by
  induction τ <;> simp [*]

end EmbedBimodal

namespace BimodalFormula
section IntTautologies
variable {P : Type u} {Q : Type v}

/-- Set of bimodal substitution instances of intuitionistic propositional tautologies over `P`,
defined via `IntProvable ∅` (equivalent to universal Heyting validity by
`IntProvable.iff_forall_eval_eq_top`). -/
def intTautologies (P : Type u) : Set (BimodalFormula P) :=
  {θ | ∃ τ : IntFormula (BimodalFormula P), IntProvable ∅ τ ∧ embedBimodal id τ = θ}
lemma intTautologies_def (P : Type u) :
    intTautologies P =
      {θ | ∃ τ : IntFormula (BimodalFormula P), IntProvable ∅ τ ∧ embedBimodal id τ = θ} := rfl
@[grind =] lemma mem_intTautologies_iff {θ : BimodalFormula P} :
    θ ∈ intTautologies P ↔
      ∃ τ : IntFormula (BimodalFormula P), IntProvable ∅ τ ∧ embedBimodal id τ = θ := Iff.rfl
/-- Any intuitionistically provable theorem `IntProvable ∅ τ` over an arbitrary index type
`Q : Type v` embeds along `σ : Q → BimodalFormula P` into `intTautologies P`. -/
theorem embedBimodal_mem_intTautologies (σ : Q → BimodalFormula P) {τ : IntFormula Q}
    (hτ : IntProvable ∅ τ) : embedBimodal σ τ ∈ intTautologies P :=
  ⟨τ.map σ, by simpa using hτ.map σ, by simp⟩
/-- Intuitionistic tautology instances are closed under simultaneous bimodal substitution. -/
theorem bind_mem_intTautologies {R : Type w} (ρ : P → BimodalFormula R) {θ : BimodalFormula P}
    (hθ : θ ∈ intTautologies P) : θ.bind ρ ∈ intTautologies R := by
  rcases hθ with ⟨τ, hτ, rfl⟩
  rw [bind_embedBimodal]; exact embedBimodal_mem_intTautologies (fun χ ↦ χ.bind ρ) hτ
/-- Implication axiom `(I1)` `φ → (ψ → φ)` belongs to `intTautologies P`. -/
theorem axI1_mem_intTautologies (φ ψ : BimodalFormula P) : φ.imp (ψ.imp φ) ∈ intTautologies P :=
  embedBimodal_mem_intTautologies id (IntProvable.axI1 (.var φ) (.var ψ))
/-- Implication distribution axiom `(I2)` belongs to `intTautologies P`. -/
theorem axI2_mem_intTautologies (φ ψ χ : BimodalFormula P) :
    (φ.imp (ψ.imp χ)).imp ((φ.imp ψ).imp (φ.imp χ)) ∈ intTautologies P :=
  embedBimodal_mem_intTautologies id (IntProvable.axI2 (.var φ) (.var ψ) (.var χ))
/-- Left conjunction elimination `(C1)` `(φ ∧ ψ) → φ` belongs to `intTautologies P`. -/
theorem axC1_mem_intTautologies (φ ψ : BimodalFormula P) : (φ.and ψ).imp φ ∈ intTautologies P :=
  embedBimodal_mem_intTautologies id (IntProvable.axC1 (.var φ) (.var ψ))
/-- Right conjunction elimination `(C2)` `(φ ∧ ψ) → ψ` belongs to `intTautologies P`. -/
theorem axC2_mem_intTautologies (φ ψ : BimodalFormula P) : (φ.and ψ).imp ψ ∈ intTautologies P :=
  embedBimodal_mem_intTautologies id (IntProvable.axC2 (.var φ) (.var ψ))
/-- Conjunction introduction `(C3)` `φ → (ψ → (φ ∧ ψ))` belongs to `intTautologies P`. -/
theorem axC3_mem_intTautologies (φ ψ : BimodalFormula P) :
    φ.imp (ψ.imp (φ.and ψ)) ∈ intTautologies P :=
  embedBimodal_mem_intTautologies id (IntProvable.axC3 (.var φ) (.var ψ))
/-- Left disjunction introduction `(D1)` `φ → (φ ∨ ψ)` belongs to `intTautologies P`. -/
theorem axD1_mem_intTautologies (φ ψ : BimodalFormula P) : φ.imp (φ.or ψ) ∈ intTautologies P :=
  embedBimodal_mem_intTautologies id (IntProvable.axD1 (.var φ) (.var ψ))
/-- Right disjunction introduction `(D2)` `ψ → (φ ∨ ψ)` belongs to `intTautologies P`. -/
theorem axD2_mem_intTautologies (φ ψ : BimodalFormula P) : ψ.imp (φ.or ψ) ∈ intTautologies P :=
  embedBimodal_mem_intTautologies id (IntProvable.axD2 (.var φ) (.var ψ))
/-- Disjunction elimination `(D3)` belongs to `intTautologies P`. -/
theorem axD3_mem_intTautologies (φ ψ χ : BimodalFormula P) :
    (φ.imp χ).imp ((ψ.imp χ).imp ((φ.or ψ).imp χ)) ∈ intTautologies P :=
  embedBimodal_mem_intTautologies id (IntProvable.axD3 (.var φ) (.var ψ) (.var χ))
/-- Ex falso quodlibet `(EFQ)` `⊥ → φ` belongs to `intTautologies P`. -/
theorem axEFQ_mem_intTautologies (φ : BimodalFormula P) : bot.imp φ ∈ intTautologies P :=
  embedBimodal_mem_intTautologies id (IntProvable.axEFQ (.var φ))
/-- Verum `⊤` belongs to `intTautologies P`. -/
theorem top_mem_intTautologies : (top : BimodalFormula P) ∈ intTautologies P :=
  embedBimodal_mem_intTautologies Empty.elim IntProvable.top
/-- Any set of bimodal formulas containing the nine standard Hilbert IPC axiom schemas and closed
under modus ponens contains all of `intTautologies P`. -/
theorem intTautologies_subset_of_hilbertAxioms {S : Set (BimodalFormula P)}
    (hmp : ∀ ⦃φ ψ : BimodalFormula P⦄, φ ∈ S → φ.imp ψ ∈ S → ψ ∈ S)
    (hI1 : ∀ φ ψ : BimodalFormula P, φ.imp (ψ.imp φ) ∈ S)
    (hI2 : ∀ φ ψ χ : BimodalFormula P,
      (φ.imp (ψ.imp χ)).imp ((φ.imp ψ).imp (φ.imp χ)) ∈ S)
    (hC1 : ∀ φ ψ : BimodalFormula P, (φ.and ψ).imp φ ∈ S)
    (hC2 : ∀ φ ψ : BimodalFormula P, (φ.and ψ).imp ψ ∈ S)
    (hC3 : ∀ φ ψ : BimodalFormula P, φ.imp (ψ.imp (φ.and ψ)) ∈ S)
    (hD1 : ∀ φ ψ : BimodalFormula P, φ.imp (φ.or ψ) ∈ S)
    (hD2 : ∀ φ ψ : BimodalFormula P, ψ.imp (φ.or ψ) ∈ S)
    (hD3 : ∀ φ ψ χ : BimodalFormula P,
      (φ.imp χ).imp ((ψ.imp χ).imp ((φ.or ψ).imp χ)) ∈ S)
    (hEFQ : ∀ φ : BimodalFormula P, bot.imp φ ∈ S) :
    intTautologies P ⊆ S := by
  rintro _ ⟨τ, hτ, rfl⟩
  have hgen : ∀ {Γ : Set (IntFormula (BimodalFormula P))} {χ : IntFormula (BimodalFormula P)},
      IntProvable Γ χ → Γ = ∅ → embedBimodal id χ ∈ S := by
    intro Γ χ hprov
    induction hprov with
    | hyp hm => intro hΓ; subst hΓ; exact False.elim hm
    | mp _ _ ih₁ ih₂ => intro hΓ; exact hmp (ih₂ hΓ) (ih₁ hΓ)
    | axI1 => exact fun _ ↦ hI1 _ _ | axI2 => exact fun _ ↦ hI2 _ _ _
    | axC1 => exact fun _ ↦ hC1 _ _ | axC2 => exact fun _ ↦ hC2 _ _
    | axC3 => exact fun _ ↦ hC3 _ _ | axD1 => exact fun _ ↦ hD1 _ _
    | axD2 => exact fun _ ↦ hD2 _ _ | axD3 => exact fun _ ↦ hD3 _ _ _
    | axEFQ => exact fun _ ↦ hEFQ _
  exact hgen hτ rfl

end IntTautologies

/-! ### Modal Axiom Instances and Schemas -/

section AxiomSchemas
variable {P : Type u}

/-- Modal distribution axiom `K_□ := □(φ → ψ) → (□φ → □ψ)`. -/
def kBoxAx (φ ψ : BimodalFormula P) : BimodalFormula P := (φ.imp ψ).box.imp (φ.box.imp ψ.box)
lemma kBoxAx_def (φ ψ : BimodalFormula P) :
    kBoxAx φ ψ = (φ.imp ψ).box.imp (φ.box.imp ψ.box) := rfl
/-- Schema of all `K_□` instances over `P`. -/
def kBoxSchema (P : Type u) : Set (BimodalFormula P) := {θ | ∃ φ ψ, θ = kBoxAx φ ψ}
lemma kBoxSchema_def (P : Type u) : kBoxSchema P = {θ | ∃ φ ψ, θ = kBoxAx φ ψ} := rfl
@[grind =] lemma mem_kBoxSchema_iff {θ : BimodalFormula P} :
    θ ∈ kBoxSchema P ↔ ∃ φ ψ, θ = kBoxAx φ ψ := Iff.rfl
@[simp] lemma kBoxAx_mem_kBoxSchema (φ ψ : BimodalFormula P) :
    kBoxAx φ ψ ∈ kBoxSchema P := ⟨φ, ψ, rfl⟩
/-- Modal distribution axiom `K_◇ := □(φ → ψ) → (◇φ → ◇ψ)`. -/
def kDiaAx (φ ψ : BimodalFormula P) : BimodalFormula P := (φ.imp ψ).box.imp (φ.dia.imp ψ.dia)
lemma kDiaAx_def (φ ψ : BimodalFormula P) :
    kDiaAx φ ψ = (φ.imp ψ).box.imp (φ.dia.imp ψ.dia) := rfl
/-- Schema of all `K_◇` instances over `P`. -/
def kDiaSchema (P : Type u) : Set (BimodalFormula P) := {θ | ∃ φ ψ, θ = kDiaAx φ ψ}
lemma kDiaSchema_def (P : Type u) : kDiaSchema P = {θ | ∃ φ ψ, θ = kDiaAx φ ψ} := rfl
@[grind =] lemma mem_kDiaSchema_iff {θ : BimodalFormula P} :
    θ ∈ kDiaSchema P ↔ ∃ φ ψ, θ = kDiaAx φ ψ := Iff.rfl
@[simp] lemma kDiaAx_mem_kDiaSchema (φ ψ : BimodalFormula P) :
    kDiaAx φ ψ ∈ kDiaSchema P := ⟨φ, ψ, rfl⟩
/-- Fischer Servi interaction axiom `FS := (◇φ → □ψ) → □(φ → ψ)`. -/
def fsAx (φ ψ : BimodalFormula P) : BimodalFormula P := (φ.dia.imp ψ.box).imp (φ.imp ψ).box
lemma fsAx_def (φ ψ : BimodalFormula P) :
    fsAx φ ψ = (φ.dia.imp ψ.box).imp (φ.imp ψ).box := rfl
/-- Schema of all `FS` instances over `P`. -/
def fsSchema (P : Type u) : Set (BimodalFormula P) := {θ | ∃ φ ψ, θ = fsAx φ ψ}
lemma fsSchema_def (P : Type u) : fsSchema P = {θ | ∃ φ ψ, θ = fsAx φ ψ} := rfl
@[grind =] lemma mem_fsSchema_iff {θ : BimodalFormula P} :
    θ ∈ fsSchema P ↔ ∃ φ ψ, θ = fsAx φ ψ := Iff.rfl
@[simp] lemma fsAx_mem_fsSchema (φ ψ : BimodalFormula P) :
    fsAx φ ψ ∈ fsSchema P := ⟨φ, ψ, rfl⟩
/-- Diamond finite-disjunction distribution axiom `DP := ◇(φ ∨ ψ) → ◇φ ∨ ◇ψ`. -/
def dpAx (φ ψ : BimodalFormula P) : BimodalFormula P := (φ.or ψ).dia.imp (φ.dia.or ψ.dia)
lemma dpAx_def (φ ψ : BimodalFormula P) :
    dpAx φ ψ = (φ.or ψ).dia.imp (φ.dia.or ψ.dia) := rfl
/-- Schema of all `DP` instances over `P`. -/
def dpSchema (P : Type u) : Set (BimodalFormula P) := {θ | ∃ φ ψ, θ = dpAx φ ψ}
lemma dpSchema_def (P : Type u) : dpSchema P = {θ | ∃ φ ψ, θ = dpAx φ ψ} := rfl
@[grind =] lemma mem_dpSchema_iff {θ : BimodalFormula P} :
    θ ∈ dpSchema P ↔ ∃ φ ψ, θ = dpAx φ ψ := Iff.rfl
@[simp] lemma dpAx_mem_dpSchema (φ ψ : BimodalFormula P) :
    dpAx φ ψ ∈ dpSchema P := ⟨φ, ψ, rfl⟩
/-- Nullary diamond normality axiom `N := ¬◇⊥`. -/
def nAx : BimodalFormula P := (bot : BimodalFormula P).dia.neg
lemma nAx_def : (nAx : BimodalFormula P) = (bot : BimodalFormula P).dia.neg := rfl
/-- Singleton schema `{N}` over `P`. -/
def nSchema (P : Type u) : Set (BimodalFormula P) := {nAx}
lemma nSchema_def (P : Type u) : nSchema P = {nAx} := rfl
@[simp, grind =] lemma mem_nSchema_iff {θ : BimodalFormula P} :
    θ ∈ nSchema P ↔ θ = nAx := Set.mem_singleton_iff
/-- Box symmetry axiom `B_□ := φ → □◇φ`. -/
def bBoxAx (φ : BimodalFormula P) : BimodalFormula P := φ.imp φ.dia.box
lemma bBoxAx_def (φ : BimodalFormula P) : bBoxAx φ = φ.imp φ.dia.box := rfl
/-- Schema of all `B_□` instances over `P`. -/
def bBoxSchema (P : Type u) : Set (BimodalFormula P) := {θ | ∃ φ, θ = bBoxAx φ}
lemma bBoxSchema_def (P : Type u) : bBoxSchema P = {θ | ∃ φ, θ = bBoxAx φ} := rfl
@[grind =] lemma mem_bBoxSchema_iff {θ : BimodalFormula P} :
    θ ∈ bBoxSchema P ↔ ∃ φ, θ = bBoxAx φ := Iff.rfl
@[simp] lemma bBoxAx_mem_bBoxSchema (φ : BimodalFormula P) : bBoxAx φ ∈ bBoxSchema P := ⟨φ, rfl⟩
/-- Diamond symmetry axiom `B_◇ := ◇□φ → φ`. -/
def bDiaAx (φ : BimodalFormula P) : BimodalFormula P := φ.box.dia.imp φ
lemma bDiaAx_def (φ : BimodalFormula P) : bDiaAx φ = φ.box.dia.imp φ := rfl
/-- Schema of all `B_◇` instances over `P`. -/
def bDiaSchema (P : Type u) : Set (BimodalFormula P) := {θ | ∃ φ, θ = bDiaAx φ}
lemma bDiaSchema_def (P : Type u) : bDiaSchema P = {θ | ∃ φ, θ = bDiaAx φ} := rfl
@[grind =] lemma mem_bDiaSchema_iff {θ : BimodalFormula P} :
    θ ∈ bDiaSchema P ↔ ∃ φ, θ = bDiaAx φ := Iff.rfl
@[simp] lemma bDiaAx_mem_bDiaSchema (φ : BimodalFormula P) : bDiaAx φ ∈ bDiaSchema P := ⟨φ, rfl⟩
/-- Box transitivity axiom `4_□ := □□φ → □φ`. -/
def fourBoxAx (φ : BimodalFormula P) : BimodalFormula P := φ.box.box.imp φ.box
lemma fourBoxAx_def (φ : BimodalFormula P) : fourBoxAx φ = φ.box.box.imp φ.box := rfl
/-- Schema of all `4_□` instances over `P`. -/
def fourBoxSchema (P : Type u) : Set (BimodalFormula P) := {θ | ∃ φ, θ = fourBoxAx φ}
lemma fourBoxSchema_def (P : Type u) : fourBoxSchema P = {θ | ∃ φ, θ = fourBoxAx φ} := rfl
@[grind =] lemma mem_fourBoxSchema_iff {θ : BimodalFormula P} :
    θ ∈ fourBoxSchema P ↔ ∃ φ, θ = fourBoxAx φ := Iff.rfl
@[simp] lemma fourBoxAx_mem_fourBoxSchema (φ : BimodalFormula P) :
    fourBoxAx φ ∈ fourBoxSchema P := ⟨φ, rfl⟩
/-- Standard box transitivity axiom `□φ → □□φ` (dual to `4_◇`, Simpson / Arisaka et al.). -/
def fourTransBoxAx (φ : BimodalFormula P) : BimodalFormula P := φ.box.imp φ.box.box
lemma fourTransBoxAx_def (φ : BimodalFormula P) : fourTransBoxAx φ = φ.box.imp φ.box.box := rfl
/-- Schema of all standard box transitivity instances `□φ → □□φ` over `P`. -/
def fourTransBoxSchema (P : Type u) : Set (BimodalFormula P) := {θ | ∃ φ, θ = fourTransBoxAx φ}
lemma fourTransBoxSchema_def (P : Type u) :
    fourTransBoxSchema P = {θ | ∃ φ, θ = fourTransBoxAx φ} := rfl
@[grind =] lemma mem_fourTransBoxSchema_iff {θ : BimodalFormula P} :
    θ ∈ fourTransBoxSchema P ↔ ∃ φ, θ = fourTransBoxAx φ := Iff.rfl
@[simp] lemma fourTransBoxAx_mem_fourTransBoxSchema (φ : BimodalFormula P) :
    fourTransBoxAx φ ∈ fourTransBoxSchema P := ⟨φ, rfl⟩
/-- Diamond transitivity axiom `4_◇ := ◇◇φ → ◇φ`. -/
def fourDiaAx (φ : BimodalFormula P) : BimodalFormula P := φ.dia.dia.imp φ.dia
lemma fourDiaAx_def (φ : BimodalFormula P) : fourDiaAx φ = φ.dia.dia.imp φ.dia := rfl
/-- Schema of all `4_◇` instances over `P`. -/
def fourDiaSchema (P : Type u) : Set (BimodalFormula P) := {θ | ∃ φ, θ = fourDiaAx φ}
lemma fourDiaSchema_def (P : Type u) : fourDiaSchema P = {θ | ∃ φ, θ = fourDiaAx φ} := rfl
@[grind =] lemma mem_fourDiaSchema_iff {θ : BimodalFormula P} :
    θ ∈ fourDiaSchema P ↔ ∃ φ, θ = fourDiaAx φ := Iff.rfl
@[simp] lemma fourDiaAx_mem_fourDiaSchema (φ : BimodalFormula P) :
    fourDiaAx φ ∈ fourDiaSchema P := ⟨φ, rfl⟩
/-- Box Euclidean axiom `5_□ := ◇φ → □◇φ`. -/
def fiveBoxAx (φ : BimodalFormula P) : BimodalFormula P := φ.dia.imp φ.dia.box
lemma fiveBoxAx_def (φ : BimodalFormula P) : fiveBoxAx φ = φ.dia.imp φ.dia.box := rfl
/-- Schema of all `5_□` instances over `P`. -/
def fiveBoxSchema (P : Type u) : Set (BimodalFormula P) := {θ | ∃ φ, θ = fiveBoxAx φ}
lemma fiveBoxSchema_def (P : Type u) : fiveBoxSchema P = {θ | ∃ φ, θ = fiveBoxAx φ} := rfl
@[grind =] lemma mem_fiveBoxSchema_iff {θ : BimodalFormula P} :
    θ ∈ fiveBoxSchema P ↔ ∃ φ, θ = fiveBoxAx φ := Iff.rfl
@[simp] lemma fiveBoxAx_mem_fiveBoxSchema (φ : BimodalFormula P) :
    fiveBoxAx φ ∈ fiveBoxSchema P := ⟨φ, rfl⟩
/-- Diamond Euclidean axiom `5_◇ := ◇□φ → □φ`. -/
def fiveDiaAx (φ : BimodalFormula P) : BimodalFormula P := φ.box.dia.imp φ.box
lemma fiveDiaAx_def (φ : BimodalFormula P) : fiveDiaAx φ = φ.box.dia.imp φ.box := rfl
/-- Schema of all `5_◇` instances over `P`. -/
def fiveDiaSchema (P : Type u) : Set (BimodalFormula P) := {θ | ∃ φ, θ = fiveDiaAx φ}
lemma fiveDiaSchema_def (P : Type u) : fiveDiaSchema P = {θ | ∃ φ, θ = fiveDiaAx φ} := rfl
@[grind =] lemma mem_fiveDiaSchema_iff {θ : BimodalFormula P} :
    θ ∈ fiveDiaSchema P ↔ ∃ φ, θ = fiveDiaAx φ := Iff.rfl
@[simp] lemma fiveDiaAx_mem_fiveDiaSchema (φ : BimodalFormula P) :
    fiveDiaAx φ ∈ fiveDiaSchema P := ⟨φ, rfl⟩
/-- Box reflexivity axiom `T_□ := □φ → φ`. -/
def tBoxAx (φ : BimodalFormula P) : BimodalFormula P := φ.box.imp φ
lemma tBoxAx_def (φ : BimodalFormula P) : tBoxAx φ = φ.box.imp φ := rfl
/-- Schema of all `T_□` instances over `P`. -/
def tBoxSchema (P : Type u) : Set (BimodalFormula P) := {θ | ∃ φ, θ = tBoxAx φ}
lemma tBoxSchema_def (P : Type u) : tBoxSchema P = {θ | ∃ φ, θ = tBoxAx φ} := rfl
@[grind =] lemma mem_tBoxSchema_iff {θ : BimodalFormula P} :
    θ ∈ tBoxSchema P ↔ ∃ φ, θ = tBoxAx φ := Iff.rfl
@[simp] lemma tBoxAx_mem_tBoxSchema (φ : BimodalFormula P) : tBoxAx φ ∈ tBoxSchema P := ⟨φ, rfl⟩
/-- Diamond reflexivity axiom `T_◇ := φ → ◇φ`. -/
def tDiaAx (φ : BimodalFormula P) : BimodalFormula P := φ.imp φ.dia
lemma tDiaAx_def (φ : BimodalFormula P) : tDiaAx φ = φ.imp φ.dia := rfl
/-- Schema of all `T_◇` instances over `P`. -/
def tDiaSchema (P : Type u) : Set (BimodalFormula P) := {θ | ∃ φ, θ = tDiaAx φ}
lemma tDiaSchema_def (P : Type u) : tDiaSchema P = {θ | ∃ φ, θ = tDiaAx φ} := rfl
@[grind =] lemma mem_tDiaSchema_iff {θ : BimodalFormula P} :
    θ ∈ tDiaSchema P ↔ ∃ φ, θ = tDiaAx φ := Iff.rfl
@[simp] lemma tDiaAx_mem_tDiaSchema (φ : BimodalFormula P) : tDiaAx φ ∈ tDiaSchema P := ⟨φ, rfl⟩
/-- Seriality axiom `D := □φ → ◇φ`. -/
def dAx (φ : BimodalFormula P) : BimodalFormula P := φ.box.imp φ.dia
lemma dAx_def (φ : BimodalFormula P) : dAx φ = φ.box.imp φ.dia := rfl
/-- Schema of all `D` instances over `P`. -/
def dSchema (P : Type u) : Set (BimodalFormula P) := {θ | ∃ φ, θ = dAx φ}
lemma dSchema_def (P : Type u) : dSchema P = {θ | ∃ φ, θ = dAx φ} := rfl
@[grind =] lemma mem_dSchema_iff {θ : BimodalFormula P} :
    θ ∈ dSchema P ↔ ∃ φ, θ = dAx φ := Iff.rfl
@[simp] lemma dAx_mem_dSchema (φ : BimodalFormula P) : dAx φ ∈ dSchema P := ⟨φ, rfl⟩

end AxiomSchemas
end BimodalFormula

end Arxiv240816428

end
