module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Timo Eckhardt, David J. Pym,
   "Base-extension Semantics for Modal Logic", arXiv:2401.13597 (v2),
   https://arxiv.org/abs/2401.13597. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_13597.ModalBES
public import Papers.arxiv_2401_13597.KripkeHilbert

import Mathlib.Tactic.Push
import Mathlib.Tactic.Tauto

/-!
# Modal Duality for Primitive Diamond

Formalization under standard Lean axioms of Section 6 of Eckhardt and Pym,
*Base-extension Semantics for Modal Logic* (`arXiv:2401.13597v2`): the five-connective modal
language `DiaModalFormula At` with primitive possibility `dia`, its base-extension semantics
`DiaValidAt`, unconditional forward duality and full `S4`/`S5` equivalence under
`IsRightUpwardModalRel`, and counterexamples to both converses for `K`, `K4`, and `KT`.

## Main declarations

- `Papers.arxiv_2401_13597.DiaModalFormula`, `Papers.arxiv_2401_13597.DiaValidAt`,
  `Papers.arxiv_2401_13597.DiaBESValid`, `Papers.arxiv_2401_13597.toDiaModal`,
  `Papers.arxiv_2401_13597.DiaModalFormula.expandDia`,
  `Papers.arxiv_2401_13597.DiaModalFormula.toKripke`,
  `Papers.arxiv_2401_13597.diaValidAt_toDiaModal_iff`: primitive-diamond syntax, translations,
  satisfaction API, and conservative agreement with `ModalValidAt`.
- `Papers.arxiv_2401_13597.DiaValidAt.dia_imp_neg_box_neg`,
  `Papers.arxiv_2401_13597.DiaValidAt.box_imp_neg_dia_neg`,
  `Papers.arxiv_2401_13597.IsRightUpwardModalRel`,
  `Papers.arxiv_2401_13597.IsGammaModalRelation.isRightUpwardModalRel_of_systemS4`,
  `Papers.arxiv_2401_13597.IsRightUpwardModalRel.diaValidAt_dia_iff_neg_box_neg`,
  `Papers.arxiv_2401_13597.IsRightUpwardModalRel.diaValidAt_box_iff_neg_dia_neg`,
  `Papers.arxiv_2401_13597.IsRightUpwardModalRel.diaValidAt_iff_expandDia`: forward duality,
  `S4`/`S5` equivalence via right-upward closure, and `K`/`K4`/`KT` converse counterexamples.

## Source correspondence

- `modalPTS.tex` (`\label{sec:Duality}`,
  lines 1070–1156): `DiaModalFormula`, `DiaValidAt`, duality theorems, and counterexamples.

## Formalization Notes

In `Lemma 14` (`\label{lem:Duality}`, lines 1085–1129), both converse implications
$\Vdash^\gamma_{\mathscr{B},\mathfrak{R}} \neg\square\neg\phi \implies
\Vdash^\gamma_{\mathscr{B},\mathfrak{R}} \lozenge\phi$ and
$\Vdash^\gamma_{\mathscr{B},\mathfrak{R}} \neg\lozenge\neg\phi \implies
\Vdash^\gamma_{\mathscr{B},\mathfrak{R}} \square\phi$ fail in general for $\gamma \in \{K, K4, KT\}$
(step `(3) → (2)` fails at non-maximal consistent bases satisfying neither $\phi$ nor
$\phi\to\bot$). Both forward directions hold unconditionally, and full equivalence holds under
`IsRightUpwardModalRel` (hence unconditionally for `S4` and `S5`). See
`README.md#formalization-notes`.
-/

public section

universe u

namespace Papers.arxiv_2401_13597

/-! ### Five-Connective Modal Language (`DiaModalFormula`) and Translations -/

/-- Five-connective modal language with primitive possibility `dia` alongside `box`. -/
inductive DiaModalFormula (At : Type u) : Type u
  | var (p : At) | bot | imp (φ ψ : DiaModalFormula At)
  | box (φ : DiaModalFormula At) | dia (φ : DiaModalFormula At)
  deriving DecidableEq

/-- `DiaModalFormula At` is inhabited by falsum `DiaModalFormula.bot`. -/
instance instInhabitedDiaModalFormula {At : Type u} : Inhabited (DiaModalFormula At) := ⟨.bot⟩

namespace DiaModalFormula

/-- Defined negation `φ.neg := φ.imp .bot`. -/
def neg {At : Type u} (φ : DiaModalFormula At) : DiaModalFormula At := φ.imp .bot
/-- Definitional expansion of `DiaModalFormula.neg`. -/
lemma neg_def {At : Type u} (φ : DiaModalFormula At) : φ.neg = φ.imp .bot := by rfl
/-- Defined verum `top := bot.neg`. -/
def top {At : Type u} : DiaModalFormula At := (.bot : DiaModalFormula At).neg
/-- Definitional expansion of `DiaModalFormula.top`. -/
lemma top_def {At : Type u} : (top : DiaModalFormula At) = (.bot : DiaModalFormula At).neg := by rfl
/-- Defined disjunction `φ.or ψ := φ.neg.imp ψ`. -/
def or {At : Type u} (φ ψ : DiaModalFormula At) : DiaModalFormula At := φ.neg.imp ψ
/-- Definitional expansion of `DiaModalFormula.or`. -/
lemma or_def {At : Type u} (φ ψ : DiaModalFormula At) : φ.or ψ = φ.neg.imp ψ := by rfl
/-- Defined conjunction `φ.and ψ := (φ.imp ψ.neg).neg`. -/
def and {At : Type u} (φ ψ : DiaModalFormula At) : DiaModalFormula At := (φ.imp ψ.neg).neg
/-- Definitional expansion of `DiaModalFormula.and`. -/
lemma and_def {At : Type u} (φ ψ : DiaModalFormula At) : φ.and ψ = (φ.imp ψ.neg).neg := by rfl

/-- Expands `DiaModalFormula At` into `UnimodalFormula At` via `dia φ ↦ ¬□¬φ`. -/
def expandDia {At : Type u} : DiaModalFormula At → UnimodalFormula At
  | .var p => .var p | .bot => .bot | .imp φ ψ => .imp φ.expandDia ψ.expandDia
  | .box φ => .box φ.expandDia | .dia φ => (φ.expandDia.neg.box).neg
/-- Definitional case-split equation for `DiaModalFormula.expandDia`. -/
lemma expandDia_def {At : Type u} (φ : DiaModalFormula At) :
    φ.expandDia = match φ with
      | .var p => .var p | .bot => .bot | .imp ψ χ => .imp ψ.expandDia χ.expandDia
      | .box ψ => .box ψ.expandDia | .dia ψ => (ψ.expandDia.neg.box).neg := by cases φ <;> rfl
/-- `expandDia` on atomic variables. -/
@[simp, grind =] lemma expandDia_var {At : Type u} (p : At) :
    (DiaModalFormula.var p).expandDia = .var p := by rfl
/-- `expandDia` on falsum `bot`. -/
@[simp, grind =] lemma expandDia_bot {At : Type u} :
    (DiaModalFormula.bot : DiaModalFormula At).expandDia = .bot := by rfl
/-- `expandDia` commutes with `imp`. -/
@[simp, grind =] lemma expandDia_imp {At : Type u} (φ ψ : DiaModalFormula At) :
    (DiaModalFormula.imp φ ψ).expandDia = φ.expandDia.imp ψ.expandDia := by rfl
/-- `expandDia` commutes with `box`. -/
@[simp, grind =] lemma expandDia_box {At : Type u} (φ : DiaModalFormula At) :
    (DiaModalFormula.box φ).expandDia = φ.expandDia.box := by rfl
/-- `expandDia` expands `dia φ` to `(φ.expandDia.neg.box).neg`. -/
@[simp, grind =] lemma expandDia_dia {At : Type u} (φ : DiaModalFormula At) :
    (DiaModalFormula.dia φ).expandDia = (φ.expandDia.neg.box).neg := by rfl
/-- `expandDia` commutes with `neg`. -/
@[simp, grind =] lemma expandDia_neg {At : Type u} (φ : DiaModalFormula At) :
    φ.neg.expandDia = φ.expandDia.neg := by rfl

/-- Translates `DiaModalFormula At` into `KripkeFormula At`. -/
def toKripke {At : Type u} : DiaModalFormula At → KripkeFormula At
  | .var p => .var p | .bot => .bot | .imp φ ψ => .imp φ.toKripke ψ.toKripke
  | .box φ => .box φ.toKripke | .dia φ => .dia φ.toKripke
/-- Definitional case-split equation for `DiaModalFormula.toKripke`. -/
lemma toKripke_def {At : Type u} (φ : DiaModalFormula At) :
    φ.toKripke = match φ with
      | .var p => .var p | .bot => .bot | .imp ψ χ => .imp ψ.toKripke χ.toKripke
      | .box ψ => .box ψ.toKripke | .dia ψ => .dia ψ.toKripke := by cases φ <;> rfl
/-- `toKripke` on atomic variables. -/
@[simp, grind =] lemma toKripke_var {At : Type u} (p : At) :
    (DiaModalFormula.var p).toKripke = .var p := by rfl
/-- `toKripke` on falsum `bot`. -/
@[simp, grind =] lemma toKripke_bot {At : Type u} :
    (DiaModalFormula.bot : DiaModalFormula At).toKripke = .bot := by rfl
/-- `toKripke` commutes with `imp`. -/
@[simp, grind =] lemma toKripke_imp {At : Type u} (φ ψ : DiaModalFormula At) :
    (DiaModalFormula.imp φ ψ).toKripke = φ.toKripke.imp ψ.toKripke := by rfl
/-- `toKripke` commutes with `box`. -/
@[simp, grind =] lemma toKripke_box {At : Type u} (φ : DiaModalFormula At) :
    (DiaModalFormula.box φ).toKripke = φ.toKripke.box := by rfl
/-- `toKripke` commutes with `dia`. -/
@[simp, grind =] lemma toKripke_dia {At : Type u} (φ : DiaModalFormula At) :
    (DiaModalFormula.dia φ).toKripke = φ.toKripke.dia := by rfl
/-- `toKripke` maps `φ.neg` to `φ.toKripke.imp .bot`. -/
@[simp, grind =] lemma toKripke_neg {At : Type u} (φ : DiaModalFormula At) :
    φ.neg.toKripke = φ.toKripke.imp .bot := by rfl
/-- Composing `toKripke` with `KripkeFormula.toUnimodal` equals `expandDia`. -/
@[simp, grind =] theorem toUnimodal_toKripke {At : Type u} (φ : DiaModalFormula At) :
    φ.toKripke.toUnimodal = φ.expandDia := by
  induction φ <;> simp [UnimodalFormula.diamond_def, UnimodalFormula.neg_def, *]

end DiaModalFormula

/-- Embeds `UnimodalFormula At` into `DiaModalFormula At`. -/
def toDiaModal {At : Type u} : UnimodalFormula At → DiaModalFormula At
  | .var p => .var p | .bot => .bot
  | .imp φ ψ => .imp (toDiaModal φ) (toDiaModal ψ) | .box φ => .box (toDiaModal φ)
/-- Definitional case-split equation for `toDiaModal`. -/
lemma toDiaModal_def {At : Type u} (φ : UnimodalFormula At) :
    toDiaModal φ = match φ with
      | .var p => .var p | .bot => .bot
      | .imp ψ χ => .imp (toDiaModal ψ) (toDiaModal χ)
      | .box ψ => .box (toDiaModal ψ) := by cases φ <;> rfl
/-- `toDiaModal` on atomic variables. -/
@[simp, grind =] lemma toDiaModal_var {At : Type u} (p : At) :
    toDiaModal (.var p : UnimodalFormula At) = .var p := by rfl
/-- `toDiaModal` on falsum `bot`. -/
@[simp, grind =] lemma toDiaModal_bot {At : Type u} :
    toDiaModal (.bot : UnimodalFormula At) = .bot := by rfl
/-- `toDiaModal` commutes with `imp`. -/
@[simp, grind =] lemma toDiaModal_imp {At : Type u} (φ ψ : UnimodalFormula At) :
    toDiaModal (φ.imp ψ) = (toDiaModal φ).imp (toDiaModal ψ) := by rfl
/-- `toDiaModal` commutes with `box`. -/
@[simp, grind =] lemma toDiaModal_box {At : Type u} (φ : UnimodalFormula At) :
    toDiaModal φ.box = (toDiaModal φ).box := by rfl
/-- `toDiaModal` commutes with `neg`. -/
@[simp, grind =] lemma toDiaModal_neg {At : Type u} (φ : UnimodalFormula At) :
    toDiaModal φ.neg = (toDiaModal φ).neg := by rfl
/-- `DiaModalFormula.expandDia` is left-inverse to `toDiaModal`. -/
@[simp, grind =] theorem expandDia_toDiaModal {At : Type u} (φ : UnimodalFormula At) :
    (toDiaModal φ).expandDia = φ := by induction φ <;> simp [*]
/-- Composing `toDiaModal` with `DiaModalFormula.toKripke` equals `toKripkeFormula`. -/
@[simp, grind =] theorem toKripke_toDiaModal {At : Type u} (φ : UnimodalFormula At) :
    (toDiaModal φ).toKripke = toKripkeFormula φ := by induction φ <;> simp [*]

/-! ### Base-Extension Satisfaction for Primitive Diamond (`DiaValidAt`) -/

/-- Modal base-extension satisfaction with independent primitive possibility `dia`. -/
def DiaValidAt {At : Type u} (ℜ : Base At → Base At → Prop) :
    Base At → DiaModalFormula At → Prop
  | B, .var p => p ∈ baseClosure B | B, .bot => ∀ p : At, p ∈ baseClosure B
  | B, .imp φ ψ => ∀ C : Base At, B ⊆ C → DiaValidAt ℜ C φ → DiaValidAt ℜ C ψ
  | B, .box φ => ∀ C D : Base At, B ⊆ C → ℜ C D → DiaValidAt ℜ D φ
  | B, .dia φ => ∀ C : Base At, B ⊆ C → ∃ D : Base At, ℜ C D ∧ DiaValidAt ℜ D φ
/-- Definitional case-split equation for `DiaValidAt`. -/
lemma diaValidAt_def {At : Type u} (ℜ : Base At → Base At → Prop) (B : Base At)
    (φ : DiaModalFormula At) :
    DiaValidAt ℜ B φ = match φ with
      | .var p => p ∈ baseClosure B | .bot => ∀ p : At, p ∈ baseClosure B
      | .imp ψ χ => ∀ C : Base At, B ⊆ C → DiaValidAt ℜ C ψ → DiaValidAt ℜ C χ
      | .box ψ => ∀ C D : Base At, B ⊆ C → ℜ C D → DiaValidAt ℜ D ψ
      | .dia ψ => ∀ C : Base At, B ⊆ C → ∃ D : Base At, ℜ C D ∧ DiaValidAt ℜ D ψ := by
  cases φ <;> rfl
/-- Atomic satisfaction clause for `DiaValidAt`. -/
@[simp, grind =] theorem diaValidAt_var {At : Type u} {ℜ : Base At → Base At → Prop} {B : Base At}
    {p : At} : DiaValidAt ℜ B (.var p) ↔ p ∈ baseClosure B := Iff.rfl
/-- Falsum satisfaction clause for `DiaValidAt`. -/
@[simp, grind =] theorem diaValidAt_bot {At : Type u} {ℜ : Base At → Base At → Prop} {B : Base At} :
    DiaValidAt ℜ B .bot ↔ ∀ p : At, p ∈ baseClosure B := Iff.rfl
/-- Satisfaction of `.bot` under `DiaValidAt` coincides with `IsInconsistent B`. -/
theorem diaValidAt_bot_iff_isInconsistent {At : Type u} {ℜ : Base At → Base At → Prop}
    {B : Base At} : DiaValidAt ℜ B .bot ↔ IsInconsistent B := by rfl
/-- Implicational satisfaction clause for `DiaValidAt`. -/
@[simp, grind =] theorem diaValidAt_imp {At : Type u} {ℜ : Base At → Base At → Prop} {B : Base At}
    {φ ψ : DiaModalFormula At} : DiaValidAt ℜ B (φ.imp ψ) ↔
      ∀ C : Base At, B ⊆ C → DiaValidAt ℜ C φ → DiaValidAt ℜ C ψ := Iff.rfl
/-- Necessity satisfaction clause for `DiaValidAt`. -/
@[simp, grind =] theorem diaValidAt_box {At : Type u} {ℜ : Base At → Base At → Prop} {B : Base At}
    {φ : DiaModalFormula At} :
    DiaValidAt ℜ B φ.box ↔ ∀ C D : Base At, B ⊆ C → ℜ C D → DiaValidAt ℜ D φ := Iff.rfl
/-- Independent possibility satisfaction clause for `DiaValidAt`. -/
@[simp, grind =] theorem diaValidAt_dia {At : Type u} {ℜ : Base At → Base At → Prop} {B : Base At}
    {φ : DiaModalFormula At} : DiaValidAt ℜ B φ.dia ↔
      ∀ C : Base At, B ⊆ C → ∃ D : Base At, ℜ C D ∧ DiaValidAt ℜ D φ := Iff.rfl
/-- Satisfaction clause for defined negation `φ.neg` under `DiaValidAt`. -/
@[simp, grind =] theorem diaValidAt_neg {At : Type u} {ℜ : Base At → Base At → Prop} {B : Base At}
    {φ : DiaModalFormula At} : DiaValidAt ℜ B φ.neg ↔
      ∀ C : Base At, B ⊆ C → DiaValidAt ℜ C φ → DiaValidAt ℜ C .bot := by
  rw [DiaModalFormula.neg_def, diaValidAt_imp]
/-- Characterization of `DiaValidAt ℜ B φ.neg` via `IsInconsistent`. -/
theorem diaValidAt_neg_iff_isInconsistent {At : Type u} {ℜ : Base At → Base At → Prop}
    {B : Base At} {φ : DiaModalFormula At} :
    DiaValidAt ℜ B φ.neg ↔ ∀ C : Base At, B ⊆ C → DiaValidAt ℜ C φ → IsInconsistent C := by
  rw [diaValidAt_neg]; rfl
/-- Defined verum `top` holds at every base under every relation `ℜ`. -/
@[simp] theorem diaValidAt_top {At : Type u} (ℜ : Base At → Base At → Prop) (B : Base At) :
    DiaValidAt ℜ B .top := by rw [DiaModalFormula.top_def, diaValidAt_neg]; exact fun _ _ h ↦ h

/-- Global `γ`-validity for `DiaModalFormula At` across all bases and `γ`-modal relations. -/
def DiaBESValid {At : Type u} (γ : Set TableAxiom) (φ : DiaModalFormula At) : Prop :=
  ∀ (B : Base At) (ℜ : Base At → Base At → Prop), IsGammaModalRelation γ ℜ → DiaValidAt ℜ B φ
/-- Definitional expansion of `DiaBESValid`. -/
lemma diaBESValid_def {At : Type u} (γ : Set TableAxiom) (φ : DiaModalFormula At) :
    DiaBESValid γ φ = (∀ (B : Base At) (ℜ : Base At → Base At → Prop),
      IsGammaModalRelation γ ℜ → DiaValidAt ℜ B φ) := by rfl
/-- Characterization of `DiaBESValid γ φ`. -/
@[simp, grind =] theorem diaBESValid_iff {At : Type u} {γ : Set TableAxiom}
    {φ : DiaModalFormula At} : DiaBESValid γ φ ↔ ∀ (B : Base At) (ℜ : Base At → Base At → Prop),
      IsGammaModalRelation γ ℜ → DiaValidAt ℜ B φ := Iff.rfl

/-- Base-extension monotonicity for `DiaValidAt`. -/
theorem DiaValidAt.mono {At : Type u} {ℜ : Base At → Base At → Prop} {B C : Base At}
    {φ : DiaModalFormula At} (h : DiaValidAt ℜ B φ) (hBC : B ⊆ C) : DiaValidAt ℜ C φ := by
  induction φ generalizing B C with
  | var _ => exact baseClosure_mono hBC h
  | bot => exact fun p ↦ baseClosure_mono hBC (h p)
  | imp _ _ _ _ => exact fun D hCD hψ ↦ h D (hBC.trans hCD) hψ
  | box _ _ => exact fun D E hCD hDE ↦ h D E (hBC.trans hCD) hDE
  | dia _ _ => exact fun D hCD ↦ h D (hBC.trans hCD)

/-- Ex falso quodlibet for `DiaValidAt`: every formula holds at an inconsistent base `B`. -/
theorem DiaValidAt.of_isInconsistent {At : Type u} {ℜ : Base At → Base At → Prop}
    (hℜ : IsModalRelation ℜ) {B : Base At} (hB : IsInconsistent B)
    (φ : DiaModalFormula At) : DiaValidAt ℜ B φ := by
  induction φ generalizing B with
  | var p => exact hB p | bot => exact hB
  | imp _ _ _ ihχ => exact fun C hBC _ ↦ ihχ (IsInconsistent.mono hBC hB)
  | box _ ih =>
    exact fun C D hBC hCD ↦ ih (hℜ.isInconsistent_of_rel (IsInconsistent.mono hBC hB) hCD)
  | dia _ ih =>
    intro C hBC
    obtain ⟨D, hCD, hD⟩ := hℜ.exists_inconsistent_of_isInconsistent (IsInconsistent.mono hBC hB)
    exact ⟨D, hCD, ih hD⟩

/-- At any maximally-consistent base `B`, `.bot` fails under `DiaValidAt`. -/
theorem IsMaxConsistent.not_diaValidAt_bot {At : Type u} {B : Base At} (hB : IsMaxConsistent B)
    (ℜ : Base At → Base At → Prop) : ¬ DiaValidAt ℜ B .bot := hB.1

/-- Truth-functional material implication at a maximally-consistent base `B` for `DiaValidAt`. -/
theorem IsMaxConsistent.diaValidAt_imp_iff {At : Type u} {ℜ : Base At → Base At → Prop}
    {B : Base At} (hB : IsMaxConsistent B) (hℜ : IsModalRelation ℜ)
    (φ ψ : DiaModalFormula At) :
    DiaValidAt ℜ B (φ.imp ψ) ↔ (¬ DiaValidAt ℜ B φ ∨ DiaValidAt ℜ B ψ) := by
  constructor
  · exact fun himp ↦ (Classical.em (DiaValidAt ℜ B φ)).imp_left (himp B Set.Subset.rfl ·) |>.symm
  · intro h C hBC hCφ
    by_cases hC : IsConsistent C
    · rw [hB.eq_of_subset_of_isConsistent hBC hC] at hCφ ⊢
      exact h.elim (fun hnotφ ↦ False.elim (hnotφ hCφ)) id
    · exact DiaValidAt.of_isInconsistent hℜ (not_isConsistent_iff_isInconsistent.mp hC) ψ

/-- Truth-functional negation at a maximally-consistent base `B` for `DiaValidAt`. -/
theorem IsMaxConsistent.diaValidAt_neg_iff {At : Type u} {ℜ : Base At → Base At → Prop}
    {B : Base At} (hB : IsMaxConsistent B) (hℜ : IsModalRelation ℜ) (φ : DiaModalFormula At) :
    DiaValidAt ℜ B φ.neg ↔ ¬ DiaValidAt ℜ B φ := by
  rw [DiaModalFormula.neg_def, hB.diaValidAt_imp_iff hℜ, or_iff_left (hB.not_diaValidAt_bot ℜ)]

/-- Kripke-world necessity behavior at a maximally-consistent base `B` for `DiaValidAt`. -/
theorem IsMaxConsistent.diaValidAt_box_iff {At : Type u} {ℜ : Base At → Base At → Prop}
    {B : Base At} (hB : IsMaxConsistent B) (hℜ : IsModalRelation ℜ) (φ : DiaModalFormula At) :
    DiaValidAt ℜ B φ.box ↔ ∀ C : Base At, ℜ B C → DiaValidAt ℜ C φ := by
  refine ⟨fun h C hBC ↦ h B C Set.Subset.rfl hBC, fun h D E hBD hDE ↦ ?_⟩
  by_cases hD : IsConsistent D
  · rw [hB.eq_of_subset_of_isConsistent hBD hD] at hDE; exact h E hDE
  · exact DiaValidAt.of_isInconsistent hℜ
      (hℜ.isInconsistent_of_rel (not_isConsistent_iff_isInconsistent.mp hD) hDE) φ

/-- Kripke-world possibility behavior at a maximally-consistent base `B` for `DiaValidAt`. -/
theorem IsMaxConsistent.diaValidAt_dia_iff {At : Type u} {ℜ : Base At → Base At → Prop}
    {B : Base At} (hB : IsMaxConsistent B) (hℜ : IsModalRelation ℜ) (φ : DiaModalFormula At) :
    DiaValidAt ℜ B φ.dia ↔ ∃ C : Base At, ℜ B C ∧ DiaValidAt ℜ C φ := by
  refine ⟨fun h ↦ h B Set.Subset.rfl, fun ⟨C, hBC, hC⟩ D hBD ↦ ?_⟩
  by_cases hD : IsConsistent D
  · rw [hB.eq_of_subset_of_isConsistent hBD hD]; exact ⟨C, hBC, hC⟩
  · obtain ⟨E, hDE, hE⟩ := hℜ.exists_inconsistent_of_isInconsistent
      (not_isConsistent_iff_isInconsistent.mp hD)
    exact ⟨E, hDE, DiaValidAt.of_isInconsistent hℜ hE φ⟩

/-- Excluded middle at maximally-consistent bases for `DiaValidAt`. -/
theorem IsMaxConsistent.diaValidAt_or_neg {At : Type u} {ℜ : Base At → Base At → Prop}
    {B : Base At} (hB : IsMaxConsistent B) (hℜ : IsModalRelation ℜ) (φ : DiaModalFormula At) :
    DiaValidAt ℜ B φ ∨ DiaValidAt ℜ B φ.neg := by
  rw [hB.diaValidAt_neg_iff hℜ]; exact Classical.em (DiaValidAt ℜ B φ)

/-- Refutation-preserving maximal extension for `DiaValidAt`; the `.dia` case uses `(d)`. -/
theorem IsModalRelation.exists_isMaxConsistent_superset_not_diaValidAt {At : Type u}
    {ℜ : Base At → Base At → Prop} (hℜ : IsModalRelation ℜ) {B : Base At}
    {φ : DiaModalFormula At} (hφ : ¬ DiaValidAt ℜ B φ) :
    ∃ B_star : Base At, B ⊆ B_star ∧ IsMaxConsistent B_star ∧ ¬ DiaValidAt ℜ B_star φ := by
  induction φ generalizing B with
  | var _ => simp only [diaValidAt_var] at hφ ⊢
             exact exists_isMaxConsistent_superset_not_mem_baseClosure hφ
  | bot => obtain ⟨B_star, hBB, hmax⟩ := IsConsistent.exists_isMaxConsistent_superset hφ
           exact ⟨B_star, hBB, hmax, hmax.not_diaValidAt_bot ℜ⟩
  | imp ψ χ _ ihχ =>
    rw [diaValidAt_imp] at hφ; push Not at hφ
    obtain ⟨C, hBC, hCψ, hCχ⟩ := hφ; obtain ⟨B_star, hCB, hmax, hnotχ⟩ := ihχ hCχ
    refine ⟨B_star, hBC.trans hCB, hmax, ?_⟩
    rw [hmax.diaValidAt_imp_iff hℜ]; push Not; exact ⟨hCψ.mono hCB, hnotχ⟩
  | box ψ _ =>
    rw [diaValidAt_box] at hφ; push Not at hφ
    obtain ⟨C, D, hBC, hCD, hnotDψ⟩ := hφ
    have hCcons : IsConsistent C := fun hCins ↦
      hnotDψ (DiaValidAt.of_isInconsistent hℜ (hℜ.isInconsistent_of_rel hCins hCD) ψ)
    obtain ⟨B_star, hCB, hmax, hBstarD⟩ := hℜ.consistent_up hCcons hCD
    exact ⟨B_star, hBC.trans hCB, hmax, fun hbox ↦ hnotDψ (hbox B_star D Set.Subset.rfl hBstarD)⟩
  | dia ψ _ =>
    rw [diaValidAt_dia] at hφ; push Not at hφ; obtain ⟨C, hBC, hC⟩ := hφ
    have hCcons : IsConsistent C := fun hCins ↦ by
      obtain ⟨D, hCD, hD⟩ := hℜ.exists_inconsistent_of_isInconsistent hCins
      exact hC D hCD (DiaValidAt.of_isInconsistent hℜ hD ψ)
    obtain ⟨B_star, hCB, hmax⟩ := hCcons.exists_isMaxConsistent_superset
    refine ⟨B_star, hBC.trans hCB, hmax, fun hdia ↦ ?_⟩
    obtain ⟨D, hBD, hDψ⟩ := hdia B_star Set.Subset.rfl
    exact hC D (hℜ.consistent_down hmax.isConsistent hBD hCB) hDψ

/-- Conservative agreement between `DiaValidAt` and `ModalValidAt` on `UnimodalFormula At`. -/
@[simp, grind =] theorem diaValidAt_toDiaModal_iff {At : Type u} (ℜ : Base At → Base At → Prop)
    (B : Base At) (φ : UnimodalFormula At) :
    DiaValidAt ℜ B (toDiaModal φ) ↔ ModalValidAt ℜ B φ := by
  induction φ generalizing B with
  | var _ => rfl | bot => rfl
  | imp _ _ ihψ ihχ => simp only [toDiaModal_imp, diaValidAt_imp, modalValidAt_imp, ihψ, ihχ]
  | box _ ih => simp only [toDiaModal_box, diaValidAt_box, modalValidAt_box, ih]

/-! ### Modal Duality (`lem:Duality`): Unconditional Forward Directions and `S4`/`S5` Equivalence -/

/-- Unconditional forward duality `(1)`: `DiaValidAt ℜ B φ.dia → DiaValidAt ℜ B φ.neg.box.neg`. -/
theorem DiaValidAt.dia_imp_neg_box_neg {At : Type u} {ℜ : Base At → Base At → Prop}
    (hℜ : IsModalRelation ℜ) {B : Base At} {φ : DiaModalFormula At}
    (h : DiaValidAt ℜ B φ.dia) : DiaValidAt ℜ B φ.neg.box.neg := by
  rw [diaValidAt_neg]; intro C hBC hbox
  rw [diaValidAt_bot_iff_isInconsistent, ← not_isConsistent_iff_isInconsistent]; intro hCcons
  obtain ⟨D, hCD, hDφ⟩ := h C hBC
  exact hℜ.consistent_rel hCcons hCD ((hbox C D Set.Subset.rfl hCD) D Set.Subset.rfl hDφ)

/-- Unconditional forward duality `(2)`: `DiaValidAt ℜ B φ.box → DiaValidAt ℜ B φ.neg.dia.neg`. -/
theorem DiaValidAt.box_imp_neg_dia_neg {At : Type u} {ℜ : Base At → Base At → Prop}
    (hℜ : IsModalRelation ℜ) {B : Base At} {φ : DiaModalFormula At}
    (h : DiaValidAt ℜ B φ.box) : DiaValidAt ℜ B φ.neg.dia.neg := by
  rw [diaValidAt_neg]; intro C hBC hdia
  rw [diaValidAt_bot_iff_isInconsistent, ← not_isConsistent_iff_isInconsistent]; intro hCcons
  obtain ⟨D, hCD, hDneg⟩ := hdia C Set.Subset.rfl
  exact hℜ.consistent_rel hCcons hCD (hDneg D Set.Subset.rfl (h C D hBC hCD))

/-- Right-upward closure on consistent targets: `ℜ B C` and consistent `D ⊇ C` imply `ℜ B D`. -/
def IsRightUpwardModalRel {At : Type u} (ℜ : Base At → Base At → Prop) : Prop :=
  ∀ B C D : Base At, IsConsistent B → ℜ B C → C ⊆ D → IsConsistent D → ℜ B D
/-- Definitional expansion of `IsRightUpwardModalRel`. -/
lemma isRightUpwardModalRel_def {At : Type u} (ℜ : Base At → Base At → Prop) :
    IsRightUpwardModalRel ℜ = (∀ B C D : Base At,
      IsConsistent B → ℜ B C → C ⊆ D → IsConsistent D → ℜ B D) := by rfl
/-- Characterization of `IsRightUpwardModalRel`. -/
@[simp, grind =] theorem isRightUpwardModalRel_iff {At : Type u} {ℜ : Base At → Base At → Prop} :
    IsRightUpwardModalRel ℜ ↔ ∀ B C D : Base At,
      IsConsistent B → ℜ B C → C ⊆ D → IsConsistent D → ℜ B D := Iff.rfl

private lemma isRightUpwardModalRel_of_refl_trans {At : Type u} {ℜ : Base At → Base At → Prop}
    (hℜ : IsModalRelation ℜ) (hrefl : ∀ x : Base At, ℜ x x)
    (htrans : ∀ x y z : Base At, ℜ x y → ℜ y z → ℜ x z) : IsRightUpwardModalRel ℜ :=
  fun B C D _ hBC hCD hD ↦ htrans B C D hBC (hℜ.consistent_down hD (hrefl D) hCD)

/-- Any `γ`-modal relation containing `axT` and `axFour` is right-upward closed. -/
theorem IsGammaModalRelation.isRightUpwardModalRel_of_mem {At : Type u} {γ : Set TableAxiom}
    {ℜ : Base At → Base At → Prop} (hℜ : IsGammaModalRelation γ ℜ) (hT : .axT ∈ γ)
    (hFour : .axFour ∈ γ) : IsRightUpwardModalRel ℜ :=
  isRightUpwardModalRel_of_refl_trans hℜ.isModalRelation
    (hℜ.isGammaFrame .axT hT) (hℜ.isGammaFrame .axFour hFour)

/-- Every `systemS4`-modal relation is right-upward closed. -/
theorem IsGammaModalRelation.isRightUpwardModalRel_of_systemS4 {At : Type u}
    {ℜ : Base At → Base At → Prop} (hℜ : IsGammaModalRelation systemS4 ℜ) :
    IsRightUpwardModalRel ℜ :=
  let hS4 := isGammaFrame_systemS4.mp hℜ.isGammaFrame
  isRightUpwardModalRel_of_refl_trans hℜ.isModalRelation hS4.1 hS4.2

/-- Every `systemS5`-modal relation is right-upward closed. -/
theorem IsGammaModalRelation.isRightUpwardModalRel_of_systemS5 {At : Type u}
    {ℜ : Base At → Base At → Prop} (hℜ : IsGammaModalRelation systemS5 ℜ) :
    IsRightUpwardModalRel ℜ :=
  let hS5 := isGammaFrame_systemS5.mp hℜ.isGammaFrame
  isRightUpwardModalRel_of_refl_trans hℜ.isModalRelation hS5.1 hS5.2.1

/-- Under `IsRightUpwardModalRel ℜ`, `DiaValidAt ℜ B φ.dia ↔ DiaValidAt ℜ B φ.neg.box.neg`. -/
theorem IsRightUpwardModalRel.diaValidAt_dia_iff_neg_box_neg {At : Type u}
    {ℜ : Base At → Base At → Prop} (hru : IsRightUpwardModalRel ℜ) (hℜ : IsModalRelation ℜ)
    (B : Base At) (φ : DiaModalFormula At) :
    DiaValidAt ℜ B φ.dia ↔ DiaValidAt ℜ B φ.neg.box.neg := by
  refine ⟨fun h ↦ h.dia_imp_neg_box_neg hℜ, fun h C hBC ↦ ?_⟩
  by_cases hC : IsConsistent C
  · by_contra hnot; push Not at hnot
    have hbox : DiaValidAt ℜ C φ.neg.box := fun E D hCE hED ↦ by
      by_cases hE : IsConsistent E
      · intro F hDF hFφ
        by_cases hF : IsConsistent F
        · exact False.elim (hnot F (hru C D F hC (hℜ.consistent_down hE hED hCE) hDF hF) hFφ)
        · exact not_isConsistent_iff_isInconsistent.mp hF
      · exact DiaValidAt.of_isInconsistent hℜ
          (hℜ.isInconsistent_of_rel (not_isConsistent_iff_isInconsistent.mp hE) hED) φ.neg
    exact hC (h C hBC hbox)
  · obtain ⟨D, hCD, hD⟩ :=
      hℜ.exists_inconsistent_of_isInconsistent (not_isConsistent_iff_isInconsistent.mp hC)
    exact ⟨D, hCD, DiaValidAt.of_isInconsistent hℜ hD φ⟩

/-- Under `IsRightUpwardModalRel ℜ`, `DiaValidAt ℜ B φ.box ↔ DiaValidAt ℜ B φ.neg.dia.neg`. -/
theorem IsRightUpwardModalRel.diaValidAt_box_iff_neg_dia_neg {At : Type u}
    {ℜ : Base At → Base At → Prop} (hru : IsRightUpwardModalRel ℜ) (hℜ : IsModalRelation ℜ)
    (B : Base At) (φ : DiaModalFormula At) :
    DiaValidAt ℜ B φ.box ↔ DiaValidAt ℜ B φ.neg.dia.neg := by
  refine ⟨fun h ↦ h.box_imp_neg_dia_neg hℜ, fun h C D hBC hCD ↦ ?_⟩
  by_cases hC : IsConsistent C
  · by_contra hnot
    obtain ⟨C_star, hCC, hCmax, hCstarD⟩ := hℜ.consistent_up hC hCD
    obtain ⟨D_star, hDD, hDmax, hnotDstar⟩ :=
      hℜ.exists_isMaxConsistent_superset_not_diaValidAt hnot
    have hCDstar := hru C_star D D_star hCmax.isConsistent hCstarD hDD hDmax.isConsistent
    have hCstar_dia : DiaValidAt ℜ C_star φ.neg.dia := (hCmax.diaValidAt_dia_iff hℜ φ.neg).mpr
      ⟨D_star, hCDstar, (hDmax.diaValidAt_neg_iff hℜ φ).mpr hnotDstar⟩
    exact hCmax.isConsistent (h C_star (hBC.trans hCC) hCstar_dia)
  · exact DiaValidAt.of_isInconsistent hℜ
      (hℜ.isInconsistent_of_rel (not_isConsistent_iff_isInconsistent.mp hC) hCD) φ

/-- For `systemS4`, `DiaValidAt ℜ B φ.dia ↔ DiaValidAt ℜ B φ.neg.box.neg` unconditionally. -/
theorem IsGammaModalRelation.diaValidAt_dia_iff_neg_box_neg_of_systemS4 {At : Type u}
    {ℜ : Base At → Base At → Prop} (hℜ : IsGammaModalRelation systemS4 ℜ) (B : Base At)
    (φ : DiaModalFormula At) : DiaValidAt ℜ B φ.dia ↔ DiaValidAt ℜ B φ.neg.box.neg :=
  hℜ.isRightUpwardModalRel_of_systemS4.diaValidAt_dia_iff_neg_box_neg hℜ.isModalRelation B φ

/-- For `systemS4`, `DiaValidAt ℜ B φ.box ↔ DiaValidAt ℜ B φ.neg.dia.neg` unconditionally. -/
theorem IsGammaModalRelation.diaValidAt_box_iff_neg_dia_neg_of_systemS4 {At : Type u}
    {ℜ : Base At → Base At → Prop} (hℜ : IsGammaModalRelation systemS4 ℜ) (B : Base At)
    (φ : DiaModalFormula At) : DiaValidAt ℜ B φ.box ↔ DiaValidAt ℜ B φ.neg.dia.neg :=
  hℜ.isRightUpwardModalRel_of_systemS4.diaValidAt_box_iff_neg_dia_neg hℜ.isModalRelation B φ

/-- Under `IsRightUpwardModalRel ℜ`, primitive-diamond satisfaction agrees with `expandDia`. -/
theorem IsRightUpwardModalRel.diaValidAt_iff_expandDia {At : Type u}
    {ℜ : Base At → Base At → Prop} (hru : IsRightUpwardModalRel ℜ) (hℜ : IsModalRelation ℜ)
    (B : Base At) (φ : DiaModalFormula At) :
    DiaValidAt ℜ B φ ↔ ModalValidAt ℜ B φ.expandDia := by
  induction φ generalizing B with
  | var _ => rfl | bot => rfl
  | imp ψ χ ihψ ihχ => simp only [diaValidAt_imp, DiaModalFormula.expandDia_imp,
      modalValidAt_imp, ihψ, ihχ]
  | box ψ ih => simp only [diaValidAt_box, DiaModalFormula.expandDia_box, modalValidAt_box, ih]
  | dia ψ ih =>
    rw [hru.diaValidAt_dia_iff_neg_box_neg hℜ]
    simp only [diaValidAt_neg, diaValidAt_box, diaValidAt_bot, DiaModalFormula.expandDia_dia,
      modalValidAt_neg, modalValidAt_box, modalValidAt_bot, ih]

/-! ### Counterexamples to Converse Modal Duality for `K`, `K4`, and `KT` -/

/-- `maxBase ∅` is maximally-consistent whenever `At` is inhabited. -/
theorem isMaxConsistent_maxBase_empty {At : Type u} (a : At) :
    IsMaxConsistent (maxBase (∅ : Set At)) :=
  isMaxConsistent_maxBase fun h ↦ by have : a ∈ (∅ : Set At) := h ▸ trivial; exact this

/-- `maxBase {q}` is maximally-consistent whenever `At` contains `p ≠ q`. -/
theorem isMaxConsistent_maxBase_singleton {At : Type u} {p q : At} (hpq : p ≠ q) :
    IsMaxConsistent (maxBase ({q} : Set At)) :=
  isMaxConsistent_maxBase fun h ↦ hpq (by have : p ∈ ({q} : Set At) := h ▸ trivial; exact this)

/-- Constructs an `IsModalRelation` from an arbitrary relation `P` on consistent bases
satisfying upward completion and downward closure, linking all inconsistent bases. -/
theorem isModalRelation_of_consistentPart {At : Type u} {P : Base At → Base At → Prop}
    (hup : ∀ B C : Base At, IsConsistent B → IsConsistent C → P B C →
      ∃ D : Base At, B ⊆ D ∧ IsMaxConsistent D ∧ P D C)
    (hdown : ∀ B C D : Base At, IsConsistent B → IsConsistent C → P B C → D ⊆ B → P D C) :
    IsModalRelation (fun X Y ↦
      (IsInconsistent X ∧ IsInconsistent Y) ∨ (IsConsistent X ∧ IsConsistent Y ∧ P X Y)) := by
  refine ⟨fun B hB ↦ ⟨⟨Set.univ, Or.inl ⟨hB, isInconsistent_univ⟩, isInconsistent_univ⟩,
      fun D hBD ↦ hBD.elim And.right (fun h ↦ False.elim (h.1 hB))⟩,
    fun _ _ hB hBC ↦ hBC.elim (fun h ↦ False.elim (hB h.1)) (fun h ↦ h.2.1), ?_, ?_⟩
  · rintro B C hB (⟨hBins, _⟩ | ⟨_, hC, hP⟩)
    · exact False.elim (hB hBins)
    · obtain ⟨D, hBD, hDmax, hPD⟩ := hup B C hB hC hP
      exact ⟨D, hBD, hDmax, Or.inr ⟨hDmax.isConsistent, hC, hPD⟩⟩
  · rintro B C hB (⟨hBins, _⟩ | ⟨_, hC, hP⟩) D hDB
    · exact False.elim (hB hBins)
    · exact Or.inr ⟨hB.mono hDB, hC, hdown B C D hB hC hP hDB⟩

private lemma isGammaModalRelation_systemK4_of_targetPred {At : Type u} (Q : Base At → Prop) :
    IsGammaModalRelation systemK4 (fun X Y ↦
      (IsInconsistent X ∧ IsInconsistent Y) ∨ (IsConsistent X ∧ IsConsistent Y ∧ Q Y)) := by
  refine ⟨isModalRelation_of_consistentPart (fun _ _ hB _ hQ ↦
      let ⟨D, hBD, hD⟩ := hB.exists_isMaxConsistent_superset; ⟨D, hBD, hD, hQ⟩)
      (fun _ _ _ _ _ hQ _ ↦ hQ), isGammaFrame_systemK4.mpr ?_⟩
  rintro X Y Z (⟨hX, hY⟩ | ⟨hX, hY, _⟩) (⟨hY', hZ⟩ | ⟨hY', hZ, hQ⟩)
  · exact Or.inl ⟨hX, hZ⟩
  · exact False.elim (hY' hY)
  · exact False.elim (hY hY')
  · exact Or.inr ⟨hX, hZ, hQ⟩

private lemma refutes_dia_of_counterRel {At : Type u} {ℜ : Base At → Base At → Prop} {B : Base At}
    (hℜ : IsModalRelation ℜ) {p q : At} (hpq : p ≠ q) (hB : IsMaxConsistent B)
    (hrel0 : ∀ C : Base At, IsConsistent C → ℜ C ∅)
    (hnot : ∀ D : Base At, ℜ B D → IsConsistent D → p ∉ baseClosure D) :
    DiaValidAt ℜ B (DiaModalFormula.var p).neg.box.neg ∧
      ¬ DiaValidAt ℜ B (DiaModalFormula.var p).dia := by
  have hFcons := (isMaxConsistent_maxBase_singleton hpq.symm).isConsistent
  have : Nonempty At := ⟨p⟩
  refine ⟨fun C _ hbox ↦ ?_, fun hdia ↦ ?_⟩
  · rw [diaValidAt_bot_iff_isInconsistent, ← not_isConsistent_iff_isInconsistent]; intro hCcons
    exact hFcons ((hbox C ∅ Set.Subset.rfl (hrel0 C hCcons)) (maxBase {p})
      (Set.empty_subset _) (by simp))
  · obtain ⟨D, hrelD, hpD⟩ := hdia B Set.Subset.rfl
    exact hnot D hrelD (hℜ.consistent_rel hB.isConsistent hrelD) hpD

private lemma classicalValidAt_neg_var_of_diaValidAt {At : Type u}
    {ℜ : Base At → Base At → Prop} {D : Base At} {p : At}
    (h : DiaValidAt ℜ D (DiaModalFormula.var p).neg) :
    ClassicalValidAt D (PropForm.var p).neg := by
  rw [diaValidAt_neg] at h; rw [PropForm.neg_def, classicalValidAt_imp]
  exact fun E hDE hpE ↦ h E hDE hpE

private lemma refutes_box_of_counterRel {At : Type u} {ℜ : Base At → Base At → Prop}
    (hℜ : IsModalRelation ℜ) {p q : At} (hpq : p ≠ q) (hrel0 : ℜ (maxBase {p}) ∅)
    (hneg : ∀ D : Base At, ℜ (maxBase {p}) D → IsConsistent D →
      ¬ ClassicalValidAt D (PropForm.var p).neg) :
    DiaValidAt ℜ (maxBase {p}) (DiaModalFormula.var p).neg.dia.neg ∧
      ¬ DiaValidAt ℜ (maxBase {p}) (DiaModalFormula.var p).box := by
  have hMp := isMaxConsistent_maxBase_singleton hpq.symm
  refine ⟨fun C hBC hdia ↦ ?_, fun hbox ↦ by simpa using hbox (maxBase {p}) ∅ Set.Subset.rfl hrel0⟩
  rw [diaValidAt_bot_iff_isInconsistent, ← not_isConsistent_iff_isInconsistent]; intro hCcons
  rw [hMp.eq_of_subset_of_isConsistent hBC hCcons] at hdia
  obtain ⟨D, hCD, hDneg⟩ := hdia (maxBase {p}) Set.Subset.rfl
  exact hneg D hCD (hℜ.consistent_rel hMp.isConsistent hCD)
    (classicalValidAt_neg_var_of_diaValidAt hDneg)

/-- `K4` (and `K`) modal counterrelation refuting `¬□¬φ → ◇φ`. -/
def dualityK4CounterRel1 {At : Type u} (p : At) (X Y : Base At) : Prop :=
  (IsInconsistent X ∧ IsInconsistent Y) ∨ (IsConsistent X ∧ IsConsistent Y ∧ p ∉ baseClosure Y)
/-- Pointwise characterization of `dualityK4CounterRel1`. -/
@[simp, grind =] theorem dualityK4CounterRel1_apply {At : Type u} (p : At) (X Y : Base At) :
    dualityK4CounterRel1 p X Y ↔ (IsInconsistent X ∧ IsInconsistent Y) ∨
      (IsConsistent X ∧ IsConsistent Y ∧ p ∉ baseClosure Y) := Iff.rfl
/-- `dualityK4CounterRel1 p` is a `systemK4`-modal relation (hence `systemK`-modal). -/
theorem isGammaModalRelation_systemK4_dualityK4CounterRel1 {At : Type u} (p : At) :
    IsGammaModalRelation systemK4 (dualityK4CounterRel1 p) :=
  isGammaModalRelation_systemK4_of_targetPred (fun Y ↦ p ∉ baseClosure Y)

/-- Refutation of `(1)` RHS → LHS under `dualityK4CounterRel1 p` at `maxBase {q}` (`p ≠ q`). -/
theorem dualityK4CounterRel1_refutes_dia_iff_neg_box_neg {At : Type u} {p q : At} (hpq : p ≠ q) :
    DiaValidAt (dualityK4CounterRel1 p) (maxBase {q}) (DiaModalFormula.var p).neg.box.neg ∧
      ¬ DiaValidAt (dualityK4CounterRel1 p) (maxBase {q}) (DiaModalFormula.var p).dia :=
  have : Nonempty At := ⟨p⟩
  refutes_dia_of_counterRel (isGammaModalRelation_systemK4_dualityK4CounterRel1 p).1 hpq
    (isMaxConsistent_maxBase_singleton hpq)
    (fun _ hC ↦ Or.inr ⟨hC, isConsistent_empty, by simp⟩)
    (fun _ hrel hD ↦ hrel.elim (fun h ↦ False.elim (hD h.2)) (fun h ↦ h.2.2))

/-- `K4` counterexample refuting universal `¬□¬φ → ◇φ`. -/
theorem not_forall_diaValidAt_dia_iff_neg_box_neg_systemK4 {At : Type u} [Nontrivial At] :
    ¬ ∀ (ℜ : Base At → Base At → Prop), IsGammaModalRelation systemK4 ℜ →
      ∀ (B : Base At) (φ : DiaModalFormula At),
        DiaValidAt ℜ B φ.neg.box.neg → DiaValidAt ℜ B φ.dia := by
  obtain ⟨p, q, hpq⟩ := exists_pair_ne At; intro h
  obtain ⟨h1, h2⟩ := dualityK4CounterRel1_refutes_dia_iff_neg_box_neg hpq
  exact h2 (h _ (isGammaModalRelation_systemK4_dualityK4CounterRel1 p) _ (.var p) h1)

/-- `K4` (and `K`) modal counterrelation refuting `¬◇¬φ → □φ`. -/
def dualityK4CounterRel2 {At : Type u} (p : At) (X Y : Base At) : Prop :=
  (IsInconsistent X ∧ IsInconsistent Y) ∨
    (IsConsistent X ∧ IsConsistent Y ∧ ¬ ClassicalValidAt Y (PropForm.var p).neg)
/-- Pointwise characterization of `dualityK4CounterRel2`. -/
@[simp, grind =] theorem dualityK4CounterRel2_apply {At : Type u} (p : At) (X Y : Base At) :
    dualityK4CounterRel2 p X Y ↔ (IsInconsistent X ∧ IsInconsistent Y) ∨
      (IsConsistent X ∧ IsConsistent Y ∧ ¬ ClassicalValidAt Y (PropForm.var p).neg) := Iff.rfl
/-- `dualityK4CounterRel2 p` is a `systemK4`-modal relation (hence `systemK`-modal). -/
theorem isGammaModalRelation_systemK4_dualityK4CounterRel2 {At : Type u} (p : At) :
    IsGammaModalRelation systemK4 (dualityK4CounterRel2 p) :=
  isGammaModalRelation_systemK4_of_targetPred (fun Y ↦ ¬ ClassicalValidAt Y (PropForm.var p).neg)

/-- Refutation of `(2)` RHS → LHS under `dualityK4CounterRel2 p` at `maxBase {p}` (`p ≠ q`). -/
theorem dualityK4CounterRel2_refutes_box_iff_neg_dia_neg {At : Type u} [Nontrivial At]
    {p q : At} (hpq : p ≠ q) :
    DiaValidAt (dualityK4CounterRel2 p) (maxBase {p}) (DiaModalFormula.var p).neg.dia.neg ∧
      ¬ DiaValidAt (dualityK4CounterRel2 p) (maxBase {p}) (DiaModalFormula.var p).box :=
  refutes_box_of_counterRel (isGammaModalRelation_systemK4_dualityK4CounterRel2 p).1 hpq
    (Or.inr ⟨(isMaxConsistent_maxBase_singleton hpq.symm).isConsistent, isConsistent_empty,
      not_classicalValidAt_empty_neg_var p⟩)
    (fun _ hrel hD ↦ hrel.elim (fun h ↦ False.elim (hD h.2)) (fun h ↦ h.2.2))

/-- `K4` counterexample refuting universal `¬◇¬φ → □φ`. -/
theorem not_forall_diaValidAt_box_iff_neg_dia_neg_systemK4 {At : Type u} [Nontrivial At] :
    ¬ ∀ (ℜ : Base At → Base At → Prop), IsGammaModalRelation systemK4 ℜ →
      ∀ (B : Base At) (φ : DiaModalFormula At),
        DiaValidAt ℜ B φ.neg.dia.neg → DiaValidAt ℜ B φ.box := by
  obtain ⟨p, q, hpq⟩ := exists_pair_ne At; intro h
  obtain ⟨h1, h2⟩ := dualityK4CounterRel2_refutes_box_iff_neg_dia_neg hpq
  exact h2 (h _ (isGammaModalRelation_systemK4_dualityK4CounterRel2 p) _ (.var p) h1)

private lemma isGammaModalRelation_systemKT_notUniq_or {At : Type u} {M : Base At}
    (hM : IsMaxConsistent M) (Q : Base At → Prop)
    (hrefl : ∀ B : Base At, IsUniqueMaxSuperset M B → Q B) :
    IsGammaModalRelation systemKT (fun X Y ↦ (IsInconsistent X ∧ IsInconsistent Y) ∨
      (IsConsistent X ∧ IsConsistent Y ∧ (¬ IsUniqueMaxSuperset M X ∨ Q Y))) := by
  refine ⟨isModalRelation_of_consistentPart (fun B _ hB _ hdisj ↦ ?_)
      (fun B _ D hB _ hdisj hDB ↦ hdisj.imp (fun hnot hu ↦
        hnot (hu.of_subset hDB (subset_of_isConsistent_of_isUniqueMaxSuperset hu hDB hB))) id),
    isGammaFrame_systemKT.mpr fun B ↦ ?_⟩
  · rcases hdisj with hnotuniq | hQ
    · rw [isUniqueMaxSuperset_iff] at hnotuniq; push Not at hnotuniq
      obtain ⟨D, hBD, hDmax, hDne⟩ : ∃ D : Base At, B ⊆ D ∧ IsMaxConsistent D ∧ D ≠ M := by
        by_cases hBM : B ⊆ M
        · obtain ⟨D, hDmax, hBD, hDM⟩ := hnotuniq hM hBM; exact ⟨D, hBD, hDmax, hDM⟩
        · obtain ⟨D, hBD, hDmax⟩ := hB.exists_isMaxConsistent_superset
          exact ⟨D, hBD, hDmax, fun heq ↦ hBM (heq ▸ hBD)⟩
      exact ⟨D, hBD, hDmax, Or.inl fun hu ↦ hDne (hu.2.2 D hDmax Set.Subset.rfl)⟩
    · obtain ⟨D, hBD, hDmax⟩ := hB.exists_isMaxConsistent_superset
      exact ⟨D, hBD, hDmax, Or.inr hQ⟩
  · by_cases hB : IsConsistent B
    · exact Or.inr ⟨hB, hB, (Classical.em (IsUniqueMaxSuperset M B)).elim (Or.inr ∘ hrefl B) Or.inl⟩
    · exact Or.inl ⟨not_isConsistent_iff_isInconsistent.mp hB,
        not_isConsistent_iff_isInconsistent.mp hB⟩

/-- `KT` (and `K`) modal counterrelation refuting `¬□¬φ → ◇φ`. -/
def dualityKTCounterRel1 {At : Type u} (p : At) (X Y : Base At) : Prop :=
  (IsInconsistent X ∧ IsInconsistent Y) ∨
    (IsConsistent X ∧ IsConsistent Y ∧ (¬ IsUniqueMaxSuperset (maxBase ∅) X ∨ p ∉ baseClosure Y))
/-- Pointwise characterization of `dualityKTCounterRel1`. -/
@[simp, grind =] theorem dualityKTCounterRel1_apply {At : Type u} (p : At) (X Y : Base At) :
    dualityKTCounterRel1 p X Y ↔ (IsInconsistent X ∧ IsInconsistent Y) ∨
      (IsConsistent X ∧ IsConsistent Y ∧
        (¬ IsUniqueMaxSuperset (maxBase ∅) X ∨ p ∉ baseClosure Y)) := Iff.rfl

/-- `dualityKTCounterRel1 p` is a reflexive `systemKT`-modal relation (hence `systemK`-modal). -/
theorem isGammaModalRelation_systemKT_dualityKTCounterRel1 {At : Type u} (p : At) :
    IsGammaModalRelation systemKT (dualityKTCounterRel1 p) :=
  isGammaModalRelation_systemKT_notUniq_or (isMaxConsistent_maxBase_empty p)
    (fun Y ↦ p ∉ baseClosure Y) fun B hu hp ↦ by
      have hp0 := (baseClosure_mono hu.2.1) hp; rw [baseClosure_maxBase] at hp0; exact hp0

/-- Refutation of `(1)` RHS → LHS under `dualityKTCounterRel1 p` at `maxBase ∅` (`p ≠ q`). -/
theorem dualityKTCounterRel1_refutes_dia_iff_neg_box_neg {At : Type u} {p q : At} (hpq : p ≠ q) :
    DiaValidAt (dualityKTCounterRel1 p) (maxBase ∅) (DiaModalFormula.var p).neg.box.neg ∧
      ¬ DiaValidAt (dualityKTCounterRel1 p) (maxBase ∅) (DiaModalFormula.var p).dia :=
  have hM0 := isMaxConsistent_maxBase_empty p; have : Nonempty At := ⟨p⟩
  refutes_dia_of_counterRel (isGammaModalRelation_systemKT_dualityKTCounterRel1 p).1 hpq hM0
    (fun _ hC ↦ Or.inr ⟨hC, isConsistent_empty, Or.inr (by simp)⟩)
    (fun _ hrel hD ↦ hrel.elim (fun h ↦ False.elim (hD h.2))
      (fun h ↦ h.2.2.elim (fun hu ↦ False.elim (hu hM0.isUniqueMaxSuperset_self)) id))

/-- `KT` counterexample refuting universal `¬□¬φ → ◇φ`. -/
theorem not_forall_diaValidAt_dia_iff_neg_box_neg_systemKT {At : Type u} [Nontrivial At] :
    ¬ ∀ (ℜ : Base At → Base At → Prop), IsGammaModalRelation systemKT ℜ →
      ∀ (B : Base At) (φ : DiaModalFormula At),
        DiaValidAt ℜ B φ.neg.box.neg → DiaValidAt ℜ B φ.dia := by
  obtain ⟨p, q, hpq⟩ := exists_pair_ne At; intro h
  obtain ⟨h1, h2⟩ := dualityKTCounterRel1_refutes_dia_iff_neg_box_neg hpq
  exact h2 (h _ (isGammaModalRelation_systemKT_dualityKTCounterRel1 p) _ (.var p) h1)

/-- `KT` (and `K`) modal counterrelation refuting `¬◇¬φ → □φ`. -/
def dualityKTCounterRel2 {At : Type u} (p : At) (X Y : Base At) : Prop :=
  (IsInconsistent X ∧ IsInconsistent Y) ∨
    (IsConsistent X ∧ IsConsistent Y ∧
      (¬ IsUniqueMaxSuperset (maxBase {p}) X ∨ ¬ ClassicalValidAt Y (PropForm.var p).neg))
/-- Pointwise characterization of `dualityKTCounterRel2`. -/
@[simp, grind =] theorem dualityKTCounterRel2_apply {At : Type u} (p : At) (X Y : Base At) :
    dualityKTCounterRel2 p X Y ↔ (IsInconsistent X ∧ IsInconsistent Y) ∨
      (IsConsistent X ∧ IsConsistent Y ∧
        (¬ IsUniqueMaxSuperset (maxBase {p}) X ∨ ¬ ClassicalValidAt Y (PropForm.var p).neg)) :=
  Iff.rfl

/-- `dualityKTCounterRel2 p` is a reflexive `systemKT`-modal relation (hence `systemK`-modal). -/
theorem isGammaModalRelation_systemKT_dualityKTCounterRel2 {At : Type u} [Nontrivial At] (p : At) :
    IsGammaModalRelation systemKT (dualityKTCounterRel2 p) := by
  obtain ⟨q, hqp⟩ := exists_ne p; have hMp := isMaxConsistent_maxBase_singleton hqp
  exact isGammaModalRelation_systemKT_notUniq_or hMp
    (fun Y ↦ ¬ ClassicalValidAt Y (PropForm.var p).neg) fun B hu ↦ by
      rw [classicalValidAt_iff_of_isUniqueMaxSuperset hu, hMp.classicalValidAt_neg_iff]; simp

/-- Refutation of `(2)` RHS → LHS under `dualityKTCounterRel2 p` at `maxBase {p}` (`p ≠ q`). -/
theorem dualityKTCounterRel2_refutes_box_iff_neg_dia_neg {At : Type u} [Nontrivial At]
    {p q : At} (hpq : p ≠ q) :
    DiaValidAt (dualityKTCounterRel2 p) (maxBase {p}) (DiaModalFormula.var p).neg.dia.neg ∧
      ¬ DiaValidAt (dualityKTCounterRel2 p) (maxBase {p}) (DiaModalFormula.var p).box :=
  have hMp := isMaxConsistent_maxBase_singleton hpq.symm
  refutes_box_of_counterRel (isGammaModalRelation_systemKT_dualityKTCounterRel2 p).1 hpq
    (Or.inr ⟨hMp.isConsistent, isConsistent_empty, Or.inr (not_classicalValidAt_empty_neg_var p)⟩)
    (fun _ hrel hD ↦ hrel.elim (fun h ↦ False.elim (hD h.2))
      (fun h ↦ h.2.2.elim (fun hu ↦ False.elim (hu hMp.isUniqueMaxSuperset_self)) id))

/-- `KT` counterexample refuting universal `¬◇¬φ → □φ`. -/
theorem not_forall_diaValidAt_box_iff_neg_dia_neg_systemKT {At : Type u} [Nontrivial At] :
    ¬ ∀ (ℜ : Base At → Base At → Prop), IsGammaModalRelation systemKT ℜ →
      ∀ (B : Base At) (φ : DiaModalFormula At),
        DiaValidAt ℜ B φ.neg.dia.neg → DiaValidAt ℜ B φ.box := by
  obtain ⟨p, q, hpq⟩ := exists_pair_ne At; intro h
  obtain ⟨h1, h2⟩ := dualityKTCounterRel2_refutes_box_iff_neg_dia_neg hpq
  exact h2 (h _ (isGammaModalRelation_systemKT_dualityKTCounterRel2 p) _ (.var p) h1)

/-- `K` counterexamples refuting universal converse modal duality `(1)` and `(2)`. -/
theorem not_forall_diaValidAt_duality_converse_systemK {At : Type u} [Nontrivial At] :
    (¬ ∀ (ℜ : Base At → Base At → Prop), IsGammaModalRelation systemK ℜ →
      ∀ (B : Base At) (φ : DiaModalFormula At),
        DiaValidAt ℜ B φ.neg.box.neg → DiaValidAt ℜ B φ.dia) ∧
    (¬ ∀ (ℜ : Base At → Base At → Prop), IsGammaModalRelation systemK ℜ →
      ∀ (B : Base At) (φ : DiaModalFormula At),
        DiaValidAt ℜ B φ.neg.dia.neg → DiaValidAt ℜ B φ.box) :=
  ⟨fun h ↦ not_forall_diaValidAt_dia_iff_neg_box_neg_systemK4
      fun ℜ hℜ ↦ h ℜ ⟨hℜ.isModalRelation, isGammaFrame_systemK ℜ⟩,
   fun h ↦ not_forall_diaValidAt_box_iff_neg_dia_neg_systemK4
      fun ℜ hℜ ↦ h ℜ ⟨hℜ.isModalRelation, isGammaFrame_systemK ℜ⟩⟩

/-- Concrete `At = ℕ`, `φ = .var 0` witnesses refuting both duality converses for `K4`, `KT`,
and `K`. -/
theorem duality_converse_counterexamples_nat :
    (IsGammaModalRelation systemK4 (dualityK4CounterRel1 (0 : ℕ)) ∧
      DiaValidAt (dualityK4CounterRel1 (0 : ℕ)) (maxBase {1})
        (DiaModalFormula.var (0 : ℕ)).neg.box.neg ∧
      ¬ DiaValidAt (dualityK4CounterRel1 (0 : ℕ)) (maxBase {1})
        (DiaModalFormula.var (0 : ℕ)).dia) ∧
    (IsGammaModalRelation systemK4 (dualityK4CounterRel2 (0 : ℕ)) ∧
      DiaValidAt (dualityK4CounterRel2 (0 : ℕ)) (maxBase {0})
        (DiaModalFormula.var (0 : ℕ)).neg.dia.neg ∧
      ¬ DiaValidAt (dualityK4CounterRel2 (0 : ℕ)) (maxBase {0})
        (DiaModalFormula.var (0 : ℕ)).box) ∧
    (IsGammaModalRelation systemKT (dualityKTCounterRel1 (0 : ℕ)) ∧
      DiaValidAt (dualityKTCounterRel1 (0 : ℕ)) (maxBase ∅)
        (DiaModalFormula.var (0 : ℕ)).neg.box.neg ∧
      ¬ DiaValidAt (dualityKTCounterRel1 (0 : ℕ)) (maxBase ∅)
        (DiaModalFormula.var (0 : ℕ)).dia) ∧
    (IsGammaModalRelation systemKT (dualityKTCounterRel2 (0 : ℕ)) ∧
      DiaValidAt (dualityKTCounterRel2 (0 : ℕ)) (maxBase {0})
        (DiaModalFormula.var (0 : ℕ)).neg.dia.neg ∧
      ¬ DiaValidAt (dualityKTCounterRel2 (0 : ℕ)) (maxBase {0})
        (DiaModalFormula.var (0 : ℕ)).box) :=
  ⟨⟨isGammaModalRelation_systemK4_dualityK4CounterRel1 0,
      dualityK4CounterRel1_refutes_dia_iff_neg_box_neg (by decide : (0 : ℕ) ≠ 1)⟩,
   ⟨isGammaModalRelation_systemK4_dualityK4CounterRel2 0,
      dualityK4CounterRel2_refutes_box_iff_neg_dia_neg (by decide : (0 : ℕ) ≠ 1)⟩,
   ⟨isGammaModalRelation_systemKT_dualityKTCounterRel1 0,
      dualityKTCounterRel1_refutes_dia_iff_neg_box_neg (by decide : (0 : ℕ) ≠ 1)⟩,
   ⟨isGammaModalRelation_systemKT_dualityKTCounterRel2 0,
      dualityKTCounterRel2_refutes_box_iff_neg_dia_neg (by decide : (0 : ℕ) ≠ 1)⟩⟩


end Papers.arxiv_2401_13597
