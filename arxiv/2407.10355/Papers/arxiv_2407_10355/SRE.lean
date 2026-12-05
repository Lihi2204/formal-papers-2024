module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jérôme Guyot, "On state complexity for
   subword-closed languages", arXiv:2407.10355, https://arxiv.org/abs/2407.10355. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2407_10355.Defs
public import Papers.arxiv_2407_10355.Substitution
import Cslib.Computability.Languages.RegularLanguage
import Mathlib.Computability.RegularExpressions
import Mathlib.Data.List.Count

/-!
# Section 3 (Part 1b): Simple Regular Expressions, Products, and Substitution Quotients

Formalization of Section 3 (`main.tex:687-846`) of Jérôme Guyot, *On state complexity for
subword-closed languages* (`arXiv:2407.10355`).

## Main definitions

- `Atom`, `AtomProduct`, `SRE`: Simple Regular Expressions and their semantics (`main.tex:690`)
- `IsDirected`, `IsSuffixProduct`: subword directedness and suffix products (`main.tex:708-725`)

## Main results

- `isDownwardClosed_iff_exists_sre`,
  `isDownwardClosed_and_directed_nonempty_iff_exists_atomProduct`,
  plus counterexamples `sre_empty_sum_one_counterexample` and `directed_not_product_counterexample`
  (`main.tex:711-717`)
- `leftQuotient_atomProduct_eq_suffix`, `zero_mem_quotientSet_atomProduct_iff`,
  `quotientSet_letterProduct_eq`, `quotients_of_products_counterexample`, and
  `two_quotients_for_ideals` (`main.tex:730-767`)
- `leftQuotient_singleSubst_nil`, `leftQuotient_singleSubst_char`, and
  `leftQuotient_singleSubst_atomProduct_char`: quotient recurrences for singular downward-closed
  substitutions (`main.tex:771-846`)
-/

public section

namespace Papers.arxiv_2407_10355

open scoped List

variable {α : Type*}

/-! ### Simple Regular Expressions (SREs), products, and directedness (`main.tex:690-722`) -/

/-- An atom of a Simple Regular Expression (`main.tex:690-692`): either a letter-atom `a + ε`
or a star-atom `B^*`. -/
inductive Atom (α : Type*)
  | letter (a : α) : Atom α
  | star (B : Set α) : Atom α

/-- Language semantics `⟦e⟧` of an atom (`main.tex:692`). -/
def Atom.eval : Atom α → Language α
  | .letter a => {[a]} + 1
  | .star B => { w | ∀ c ∈ w, c ∈ B }

/-- `⟦letter a⟧ = {[a]} + 1`. -/
@[simp]
theorem Atom.eval_letter (a : α) : Atom.eval (Atom.letter a) = {[a]} + 1 := by
  simp [Atom.eval]

/-- `w ∈ ⟦star B⟧ ↔ ∀ c ∈ w, c ∈ B`. -/
@[simp]
theorem Atom.mem_eval_star {B : Set α} {w : List α} :
    w ∈ Atom.eval (Atom.star B) ↔ ∀ c ∈ w, c ∈ B := by
  simp [Atom.eval]; rfl

/-- `[] ∈ Atom.eval e` for every atom `e`. -/
theorem Atom.nil_mem_eval (e : Atom α) : [] ∈ Atom.eval e := by
  cases e with
  | letter a => exact Or.inr rfl
  | star B => simp

/-- Every atom denotes a downward-closed language. -/
theorem Atom.isDownwardClosed_eval (e : Atom α) : IsDownwardClosed (Atom.eval e) := by
  rw [isDownwardClosed_iff]
  intro x y hxy hy
  cases e with
  | letter a =>
    rw [Atom.eval_letter, Language.mem_add, Language.mem_one] at hy ⊢
    rcases hy with ha | rfl
    · have ha' : y = [a] := ha
      subst ha'
      cases hxy with
      | cons _ h => exact Or.inr (List.sublist_nil.mp h)
      | cons_cons _ h => rw [List.sublist_nil.mp h]; exact Or.inl rfl
    · exact Or.inr (List.sublist_nil.mp hxy)
  | star B =>
    rw [Atom.mem_eval_star] at hy ⊢
    exact fun c hc ↦ hy c (hxy.subset hc)

/-- A product of atoms (`main.tex:694`). -/
abbrev AtomProduct (α : Type*) := List (Atom α)

/-- Language semantics `⟦I⟧` of a product of atoms (`main.tex:694`; empty product = `{ε}`). -/
def AtomProduct.eval : AtomProduct α → Language α
  | [] => 1
  | e :: I => Atom.eval e * AtomProduct.eval I

/-- `AtomProduct.eval [] = 1`. -/
@[simp]
theorem AtomProduct.eval_nil : AtomProduct.eval ([] : AtomProduct α) = 1 := by
  simp [AtomProduct.eval]

/-- `AtomProduct.eval (e :: I) = Atom.eval e * AtomProduct.eval I`. -/
@[simp]
theorem AtomProduct.eval_cons (e : Atom α) (I : AtomProduct α) :
    AtomProduct.eval (e :: I) = Atom.eval e * AtomProduct.eval I := by
  simp [AtomProduct.eval]

/-- `AtomProduct.eval (I₁ ++ I₂) = AtomProduct.eval I₁ * AtomProduct.eval I₂`. -/
theorem AtomProduct.eval_append (I₁ I₂ : AtomProduct α) :
    AtomProduct.eval (I₁ ++ I₂) = AtomProduct.eval I₁ * AtomProduct.eval I₂ := by
  induction I₁ with
  | nil => simp
  | cons e I₁ ih => simp [ih, mul_assoc]

/-- `[] ∈ AtomProduct.eval I` for every product of atoms `I`. -/
theorem AtomProduct.nil_mem_eval (I : AtomProduct α) : [] ∈ AtomProduct.eval I := by
  induction I with
  | nil => exact rfl
  | cons e I ih =>
    rw [AtomProduct.eval_cons, Language.mem_mul]
    exact ⟨[], Atom.nil_mem_eval e, [], ih, rfl⟩

/-- Every product of atoms denotes a downward-closed language. -/
theorem AtomProduct.isDownwardClosed_eval (I : AtomProduct α) :
    IsDownwardClosed (AtomProduct.eval I) := by
  induction I with
  | nil =>
    rw [AtomProduct.eval_nil, isDownwardClosed_iff]
    intro x y hxy hy
    rw [Language.mem_one] at hy ⊢
    exact List.sublist_nil.mp (hy ▸ hxy)
  | cons e I ih =>
    rw [AtomProduct.eval_cons, isDownwardClosed_iff]
    intro x y hxy hy
    rw [Language.mem_mul] at hy ⊢
    rcases hy with ⟨z₁, hz₁, z₂, hz₂, rfl⟩
    rcases List.sublist_append_iff.mp hxy with ⟨x₁, x₂, rfl, hx₁, hx₂⟩
    exact ⟨x₁, isDownwardClosed_iff.mp (Atom.isDownwardClosed_eval e) hx₁ hz₁,
      x₂, isDownwardClosed_iff.mp ih hx₂ hz₂, rfl⟩

/-- A Simple Regular Expression (SRE) is a finite sum of products of atoms (`main.tex:696`).
(Repaired: empty sum denotes `∅ = 0` so that downward-closed `∅` is an SRE.) -/
abbrev SRE (α : Type*) := List (AtomProduct α)

/-- Language semantics `⟦E⟧` of an SRE (`main.tex:696`, repaired with empty sum = `0`). -/
def SRE.eval : SRE α → Language α
  | [] => 0
  | I :: E => AtomProduct.eval I + SRE.eval E

/-- `SRE.eval [] = 0`. -/
@[simp]
theorem SRE.eval_nil : SRE.eval ([] : SRE α) = 0 := by
  simp [SRE.eval]

/-- `SRE.eval (I :: E) = AtomProduct.eval I + SRE.eval E`. -/
@[simp]
theorem SRE.eval_cons (I : AtomProduct α) (E : SRE α) :
    SRE.eval (I :: E) = AtomProduct.eval I + SRE.eval E := by
  simp [SRE.eval]

/-- `SRE.eval (E₁ ++ E₂) = SRE.eval E₁ + SRE.eval E₂`. -/
theorem SRE.eval_append (E₁ E₂ : SRE α) : SRE.eval (E₁ ++ E₂) = SRE.eval E₁ + SRE.eval E₂ := by
  induction E₁ with
  | nil => simp
  | cons I E₁ ih => simp [ih, add_assoc]

/-- Concatenation of two SREs by distributing products. -/
def SRE.mul (E₁ E₂ : SRE α) : SRE α :=
  E₁.flatMap fun I₁ ↦ E₂.map fun I₂ ↦ I₁ ++ I₂

/-- `SRE.eval (SRE.mul E₁ E₂) = SRE.eval E₁ * SRE.eval E₂`. -/
theorem SRE.eval_mul (E₁ E₂ : SRE α) : SRE.eval (SRE.mul E₁ E₂) = SRE.eval E₁ * SRE.eval E₂ := by
  have hmap : ∀ (I₁ : AtomProduct α) (E : SRE α),
      SRE.eval (E.map fun I₂ ↦ I₁ ++ I₂) = AtomProduct.eval I₁ * SRE.eval E := by
    intro I₁ E
    induction E with
    | nil => simp
    | cons I₂ E ih =>
      simp only [List.map_cons, SRE.eval_cons, AtomProduct.eval_append, ih, mul_add]
  induction E₁ with
  | nil => simp [SRE.mul]
  | cons I₁ E₁ ih =>
    simp only [SRE.mul, List.flatMap_cons, SRE.eval_append, hmap, SRE.eval_cons, add_mul]
    exact congrArg (AtomProduct.eval I₁ * SRE.eval E₂ + ·) ih

/-- Every SRE denotes a downward-closed language. -/
theorem SRE.isDownwardClosed_eval (E : SRE α) : IsDownwardClosed (SRE.eval E) := by
  induction E with
  | nil =>
    rw [SRE.eval_nil, isDownwardClosed_iff]
    intro _ _ _ hy; exact hy.elim
  | cons I E ih =>
    rw [SRE.eval_cons, isDownwardClosed_iff]
    intro x y hxy hy
    rcases hy with hy | hy
    · exact Or.inl (isDownwardClosed_iff.mp (AtomProduct.isDownwardClosed_eval I) hxy hy)
    · exact Or.inr (isDownwardClosed_iff.mp ih hxy hy)

/-- Directedness of a language under the subword order (`main.tex:708-709`). -/
def IsDirected (L : Language α) : Prop :=
  ∀ x ∈ L, ∀ y ∈ L, ∃ z ∈ L, x <+ z ∧ y <+ z

/-- Explicit characterization of `IsDirected`. -/
theorem isDirected_iff {L : Language α} :
    IsDirected L ↔ ∀ x ∈ L, ∀ y ∈ L, ∃ z ∈ L, x <+ z ∧ y <+ z := by
  unfold IsDirected; rfl

/-- Every atom denotes a directed language. -/
theorem Atom.isDirected_eval (e : Atom α) : IsDirected (Atom.eval e) := by
  rw [isDirected_iff]
  intro x hx y hy
  cases e with
  | letter a =>
    rw [Atom.eval_letter, Language.mem_add, Language.mem_one] at hx hy
    refine ⟨[a], Or.inl rfl, ?_, ?_⟩
    · rcases hx with hx | rfl
      · have hx' : x = [a] := hx; subst hx'; exact List.Sublist.refl _
      · exact List.nil_sublist _
    · rcases hy with hy | rfl
      · have hy' : y = [a] := hy; subst hy'; exact List.Sublist.refl _
      · exact List.nil_sublist _
  | star B =>
    rw [Atom.mem_eval_star] at hx hy
    refine ⟨x ++ y, ?_, List.sublist_append_left x y, List.sublist_append_right x y⟩
    rw [Atom.mem_eval_star]
    intro c hc
    rcases List.mem_append.mp hc with hc | hc
    · exact hx c hc
    · exact hy c hc

/-- Every product of atoms denotes a directed language. -/
theorem AtomProduct.isDirected_eval (I : AtomProduct α) : IsDirected (AtomProduct.eval I) := by
  induction I with
  | nil =>
    rw [AtomProduct.eval_nil, isDirected_iff]
    intro x hx y hy
    rw [Language.mem_one] at hx hy
    subst hx hy
    exact ⟨[], rfl, .slnil, .slnil⟩
  | cons e I ih =>
    rw [AtomProduct.eval_cons, isDirected_iff]
    intro x hx y hy
    rw [Language.mem_mul] at hx hy
    rcases hx with ⟨x₁, hx₁, x₂, hx₂, rfl⟩
    rcases hy with ⟨y₁, hy₁, y₂, hy₂, rfl⟩
    rcases isDirected_iff.mp (Atom.isDirected_eval e) x₁ hx₁ y₁ hy₁ with ⟨z₁, hz₁, hx₁z, hy₁z⟩
    rcases isDirected_iff.mp ih x₂ hx₂ y₂ hy₂ with ⟨z₂, hz₂, hx₂z, hy₂z⟩
    exact ⟨z₁ ++ z₂, ⟨z₁, hz₁, z₂, hz₂, rfl⟩, hx₁z.append hx₂z, hy₁z.append hy₂z⟩

/-- `downClosure (L∗) = Atom.eval (Atom.star (langAlphabet L))`. -/
private theorem downClosure_kstar (L : Language α) :
    downClosure (KStar.kstar L) = Atom.eval (Atom.star (langAlphabet L)) := by
  ext w
  rw [mem_downClosure, Atom.mem_eval_star]
  constructor
  · rintro ⟨u, hu, hwu⟩ c hc
    have hcu : c ∈ u := hwu.subset hc
    rcases Language.mem_kstar.mp hu with ⟨S, rfl, hS⟩
    rcases List.mem_flatten.mp hcu with ⟨t, htS, hct⟩
    exact mem_langAlphabet.mpr ⟨t, hS t htS, hct⟩
  · intro hall
    induction w with
    | nil => exact ⟨[], Language.nil_mem_kstar L, .slnil⟩
    | cons c ws ih =>
      rcases mem_langAlphabet.mp (hall c List.mem_cons_self) with ⟨t, htL, hct⟩
      rcases ih (fun d hd ↦ hall d (List.mem_cons_of_mem c hd)) with ⟨u, huL, hwsu⟩
      rcases Language.mem_kstar.mp huL with ⟨S, rfl, hS⟩
      refine ⟨t ++ S.flatten, Language.mem_kstar.mpr ⟨t :: S, rfl, ?_⟩,
        (List.singleton_sublist.mpr hct).append hwsu⟩
      intro y hy
      rcases List.mem_cons.mp hy with rfl | hyS
      · exact htL
      · exact hS y hyS

/-- Every regular expression's downward closure is denoted by an SRE. -/
private theorem exists_sre_downClosure_regex (r : RegularExpression α) :
    ∃ E : SRE α, SRE.eval E = downClosure r.matches' := by
  induction r with
  | zero =>
    refine ⟨[], ?_⟩
    ext w
    rw [SRE.eval_nil, mem_downClosure, RegularExpression.zero_def, RegularExpression.matches'_zero]
    simp
  | epsilon =>
    refine ⟨[[]], ?_⟩
    ext w
    rw [SRE.eval_cons, SRE.eval_nil, add_zero, AtomProduct.eval_nil, mem_downClosure,
      RegularExpression.one_def, RegularExpression.matches'_epsilon]
    simp [Language.mem_one]
  | char a =>
    refine ⟨[[.letter a]], ?_⟩
    ext w
    rw [SRE.eval_cons, SRE.eval_nil, add_zero, AtomProduct.eval_cons, AtomProduct.eval_nil,
      mul_one, Atom.eval_letter, RegularExpression.matches'_char, mem_downClosure,
      Language.mem_add, Language.mem_one]
    constructor
    · rintro (ha | rfl)
      · have ha' : w = [a] := ha
        subst ha'; exact ⟨[a], rfl, List.Sublist.refl _⟩
      · exact ⟨[a], rfl, List.nil_sublist _⟩
    · rintro ⟨u, hu, hw⟩
      have hu' : u = [a] := hu
      subst hu'
      cases hw with
      | cons _ h => exact Or.inr (List.sublist_nil.mp h)
      | cons_cons _ h => rw [List.sublist_nil.mp h]; exact Or.inl rfl
  | plus r₁ r₂ ih₁ ih₂ =>
    rcases ih₁ with ⟨E₁, hE₁⟩
    rcases ih₂ with ⟨E₂, hE₂⟩
    refine ⟨E₁ ++ E₂, ?_⟩
    rw [SRE.eval_append, hE₁, hE₂, ← downClosure_add, RegularExpression.plus_def,
      RegularExpression.matches'_add]
  | comp r₁ r₂ ih₁ ih₂ =>
    rcases ih₁ with ⟨E₁, hE₁⟩
    rcases ih₂ with ⟨E₂, hE₂⟩
    refine ⟨SRE.mul E₁ E₂, ?_⟩
    rw [SRE.eval_mul, hE₁, hE₂, ← downClosure_mul, RegularExpression.comp_def,
      RegularExpression.matches'_mul]
  | star r _ =>
    refine ⟨[[.star (langAlphabet r.matches')]], ?_⟩
    rw [SRE.eval_cons, SRE.eval_nil, add_zero, AtomProduct.eval_cons, AtomProduct.eval_nil,
      mul_one, RegularExpression.matches'_star, downClosure_kstar]

/-- Theorem (`main.tex:711-716`, Abdulla et al. 2004 / Finkel–Goubault-Larrecq), part 1:
on a finite alphabet `α`, a language `L` is downward closed iff it is denoted by an SRE. -/
theorem isDownwardClosed_iff_exists_sre [Finite α] (L : Language α) :
    IsDownwardClosed L ↔ ∃ E : SRE α, SRE.eval E = L := by
  constructor
  · intro hL
    have hreg : L.IsRegular := isRegular_of_isDownwardClosed hL
    rcases Cslib.Language.IsRegular.iff_regex.mp hreg with ⟨r, hr⟩
    rcases exists_sre_downClosure_regex r with ⟨E, hE⟩
    refine ⟨E, ?_⟩
    rw [hE, ← hr]
    exact le_antisymm (fun x hx ↦ let ⟨y, hy, hxy⟩ := mem_downClosure.mp hx
      isDownwardClosed_iff.mp hL hxy hy) (subset_downClosure L)
  · rintro ⟨E, rfl⟩
    exact SRE.isDownwardClosed_eval E

/-- Helper: in a directed language `L`, every finite list of words in `L` has a common superword
in `L`. -/
private theorem exists_upper_bound_of_isDirected {L : Language α} (hdir : IsDirected L)
    (hne : ∃ w, w ∈ L) (xs : List (List α)) (hxs : ∀ x ∈ xs, x ∈ L) :
    ∃ z ∈ L, ∀ x ∈ xs, x <+ z := by
  induction xs with
  | nil =>
    rcases hne with ⟨w, hw⟩
    exact ⟨w, hw, fun _ h ↦ by cases h⟩
  | cons a xs ih =>
    rcases ih (fun x hx ↦ hxs x (List.mem_cons_of_mem a hx)) with ⟨z₁, hz₁, hsub₁⟩
    rcases isDirected_iff.mp hdir a (hxs a List.mem_cons_self) z₁ hz₁ with ⟨z, hz, haz, hz₁z⟩
    refine ⟨z, hz, fun x hx ↦ ?_⟩
    rcases List.mem_cons.mp hx with rfl | hx'
    · exact haz
    · exact (hsub₁ x hx').trans hz₁z

/-- Membership in `SRE.eval E` is equivalent to membership in `AtomProduct.eval I` for some
`I ∈ E`. -/
theorem mem_sre_eval_iff {E : SRE α} {w : List α} :
    w ∈ SRE.eval E ↔ ∃ I ∈ E, w ∈ AtomProduct.eval I := by
  induction E with
  | nil => simp
  | cons I E ih =>
    simp only [SRE.eval_cons, Language.mem_add, List.mem_cons, ih]
    constructor
    · rintro (h | ⟨J, hJ, hwJ⟩)
      · exact ⟨I, Or.inl rfl, h⟩
      · exact ⟨J, Or.inr hJ, hwJ⟩
    · rintro ⟨J, rfl | hJ, hwJ⟩
      · exact Or.inl hwJ
      · exact Or.inr ⟨J, hJ, hwJ⟩

/-- Theorem (`main.tex:711-716`), part 2 (repaired): on a finite alphabet `α`, a language `L`
is downward closed, directed, and nonempty iff it is denoted by a single product of atoms. -/
theorem isDownwardClosed_and_directed_nonempty_iff_exists_atomProduct [Finite α] (L : Language α) :
    (IsDownwardClosed L ∧ IsDirected L ∧ ∃ w, w ∈ L) ↔
      ∃ I : AtomProduct α, AtomProduct.eval I = L := by
  constructor
  · rintro ⟨hL, hdir, hne⟩
    rcases (isDownwardClosed_iff_exists_sre L).mp hL with ⟨E, rfl⟩
    by_contra hnone
    push Not at hnone
    have hnot_sub : ∀ I ∈ E, ∃ x ∈ SRE.eval E, x ∉ AtomProduct.eval I := by
      intro I hI
      by_contra hall
      push Not at hall
      apply hnone I
      apply le_antisymm
      · intro w hw; exact mem_sre_eval_iff.mpr ⟨I, hI, hw⟩
      · exact hall
    have hxs : ∃ f : AtomProduct α → List α,
        ∀ I ∈ E, f I ∈ SRE.eval E ∧ f I ∉ AtomProduct.eval I := by
      classical
      refine ⟨fun I ↦ if h : I ∈ E then (hnot_sub I h).choose else [], fun I hI ↦ ?_⟩
      simp only [hI, ↓reduceDIte]
      exact (hnot_sub I hI).choose_spec
    rcases hxs with ⟨f, hf⟩
    rcases exists_upper_bound_of_isDirected hdir hne (E.map f) (fun x hx ↦ by
      rcases List.mem_map.mp hx with ⟨I, hI, rfl⟩
      exact (hf I hI).1) with ⟨z, hz, hsub⟩
    rcases mem_sre_eval_iff.mp hz with ⟨I₀, hI₀, hzI₀⟩
    have hfz : f I₀ <+ z := hsub (f I₀) (List.mem_map_of_mem hI₀)
    exact (hf I₀ hI₀).2 (isDownwardClosed_iff.mp (AtomProduct.isDownwardClosed_eval I₀) hfz hzI₀)
  · rintro ⟨I, rfl⟩
    exact ⟨AtomProduct.isDownwardClosed_eval I, AtomProduct.isDirected_eval I,
      ⟨[], AtomProduct.nil_mem_eval I⟩⟩

/-- Case-1 counterexample to `main.tex:696` (defining empty sum as `ε`):
if the empty sum denoted `1 = {ε}`, then every SRE would contain `[]`, so downward-closed `0`
could not be represented. -/
theorem sre_empty_sum_one_counterexample (α : Type*) :
    IsDownwardClosed (0 : Language α) ∧
      ∀ E : SRE α, [] ∈ (E.foldr (fun I L ↦ AtomProduct.eval I + L) (1 : Language α)) := by
  refine ⟨by rw [isDownwardClosed_iff]; intro _ _ _ h; exact h.elim, fun E ↦ ?_⟩
  induction E with
  | nil => exact rfl
  | cons I E ih => exact Or.inr ih

/-- Case-1 counterexample to bare directedness in `main.tex:715`:
both `∅` (empty) and `{[0]}` (not downward closed) are directed yet not definable by any
product of atoms. -/
theorem directed_not_product_counterexample :
    (IsDirected (0 : Language (Fin 1)) ∧ ∀ I : AtomProduct (Fin 1), AtomProduct.eval I ≠ 0) ∧
    (IsDirected ({[(0 : Fin 1)]} : Language (Fin 1)) ∧
      ∀ I : AtomProduct (Fin 1), AtomProduct.eval I ≠ ({[(0 : Fin 1)]} : Language (Fin 1))) := by
  refine ⟨⟨by rw [isDirected_iff]; intro _ h; exact h.elim, fun I h ↦ ?_⟩,
    ⟨by rw [isDirected_iff]; intro x hx y hy
        have hx' : x = [0] := hx
        have hy' : y = [0] := hy
        subst hx' hy'
        exact ⟨[0], rfl, List.Sublist.refl _, List.Sublist.refl _⟩, fun I h ↦ ?_⟩⟩
  · have hnil : ([] : List (Fin 1)) ∈ (0 : Language (Fin 1)) := h ▸ AtomProduct.nil_mem_eval I
    exact hnil
  · have hnil : ([] : List (Fin 1)) ∈ ({[(0 : Fin 1)]} : Language (Fin 1)) :=
      h ▸ AtomProduct.nil_mem_eval I
    have hnil' : ([] : List (Fin 1)) = [0] := hnil
    exact List.cons_ne_nil 0 [] hnil'.symm

/-! ### Suffix products and quotients of products (`main.tex:723-768`) -/

/-- Definition (`main.tex:723-725`): `I'` is a suffix product of `I` iff `I' <:+ I`. -/
def IsSuffixProduct (I' I : AtomProduct α) : Prop :=
  I' <:+ I

/-- Explicit characterization of `IsSuffixProduct`. -/
theorem isSuffixProduct_iff {I' I : AtomProduct α} : IsSuffixProduct I' I ↔ I' <:+ I := by
  unfold IsSuffixProduct; rfl

/-- Single-letter quotient of a letter-atom `(a + ε)` by `[a]` is `1` (`main.tex:744-753`). -/
theorem leftQuotient_atom_letter_eq_one (a : α) :
    (Atom.eval (.letter a)).leftQuotient [a] = 1 := by
  ext y
  rw [Atom.eval_letter, Language.mem_leftQuotient, Language.mem_add, Language.mem_one,
    Language.mem_one]
  constructor
  · rintro (ha | hnil)
    · have ha' : a :: y = [a] := ha
      exact (List.cons.inj ha').2
    · exact absurd hnil (List.cons_ne_nil _ _)
  · rintro rfl; exact Or.inl rfl

/-- Single-letter quotient of a letter-atom `(a + ε)` by `[b]` with `a ≠ b` is `0`
(`main.tex:744-753`). -/
theorem leftQuotient_atom_letter_eq_zero {a b : α} (hab : a ≠ b) :
    (Atom.eval (.letter a)).leftQuotient [b] = 0 := by
  ext y
  rw [Atom.eval_letter, Language.mem_leftQuotient, Language.mem_add, Language.mem_one]
  simp only [Language.notMem_zero, iff_false, not_or]
  refine ⟨fun ha ↦ ?_, List.cons_ne_nil _ _⟩
  have ha' : b :: y = [a] := ha
  exact hab (List.cons.inj ha').1.symm

/-- Single-letter quotient of a star-atom `B^*` by `[b]` with `b ∈ B` is `B^*`
(`main.tex:744-753`). -/
theorem leftQuotient_atom_star_eq_self {B : Set α} {b : α} (hb : b ∈ B) :
    (Atom.eval (.star B)).leftQuotient [b] = Atom.eval (.star B) := by
  ext y
  rw [Language.mem_leftQuotient, Atom.mem_eval_star, Atom.mem_eval_star]
  constructor
  · intro h c hc; exact h c (List.mem_cons_of_mem b hc)
  · intro h c hc
    rcases List.mem_cons.mp hc with rfl | hc'
    · exact hb
    · exact h c hc'

/-- Single-letter quotient of a star-atom `B^*` by `[b]` with `b ∉ B` is `0`
(`main.tex:744-753`). -/
theorem leftQuotient_atom_star_eq_zero {B : Set α} {b : α} (hb : b ∉ B) :
    (Atom.eval (.star B)).leftQuotient [b] = 0 := by
  ext y
  rw [Language.mem_leftQuotient, Atom.mem_eval_star]
  simp only [Language.notMem_zero, iff_false, not_forall]
  exact ⟨b, List.mem_cons_self, hb⟩

/-- Every suffix product satisfies `AtomProduct.eval I' ≤ AtomProduct.eval I`. -/
theorem AtomProduct.eval_le_of_isSuffix {I' I : AtomProduct α} (h : I' <:+ I) :
    AtomProduct.eval I' ≤ AtomProduct.eval I := by
  rcases h with ⟨P, rfl⟩
  rw [AtomProduct.eval_append]
  intro y hy
  exact ⟨[], AtomProduct.nil_mem_eval P, y, hy, rfl⟩

/-- Single-letter quotient of a product of atoms is either `0` or a suffix product. -/
theorem leftQuotient_atomProduct_char_eq_suffix (I : AtomProduct α) (b : α) :
    (AtomProduct.eval I).leftQuotient [b] = 0 ∨
      ∃ I' : AtomProduct α, I' <:+ I ∧
        (AtomProduct.eval I).leftQuotient [b] = AtomProduct.eval I' := by
  classical
  induction I with
  | nil =>
    left
    ext y
    simp [Language.mem_leftQuotient, Language.mem_one]
  | cons e I ih =>
    rw [AtomProduct.eval_cons,
      leftQuotient_mul_char_of_isDownwardClosed (Atom.isDownwardClosed_eval e)
        ⟨[], Atom.nil_mem_eval e⟩]
    cases e with
    | letter a =>
      by_cases hab : a = b
      · subst hab
        right
        refine ⟨I, List.suffix_cons _ _, ?_⟩
        rw [leftQuotient_atom_letter_eq_one, one_mul]
        apply le_antisymm
        · intro y hy
          rcases hy with hy | hy
          · exact hy
          · have hy' : y ∈ (AtomProduct.eval I).leftQuotient [a] := hy
            rw [Language.mem_leftQuotient] at hy'
            exact isDownwardClosed_iff.mp (AtomProduct.isDownwardClosed_eval I)
              (List.sublist_cons_self a y) hy'
        · intro y hy; exact Or.inl hy
      · rw [leftQuotient_atom_letter_eq_zero hab, zero_mul, zero_add]
        rcases ih with h0 | ⟨I', hI', hEq⟩
        · exact Or.inl h0
        · exact Or.inr ⟨I', hI'.trans (List.suffix_cons _ _), hEq⟩
    | star B =>
      by_cases hb : b ∈ B
      · right
        refine ⟨.star B :: I, List.suffix_refl _, ?_⟩
        rw [leftQuotient_atom_star_eq_self hb, AtomProduct.eval_cons]
        apply le_antisymm
        · intro y hy
          rcases hy with hy | hy
          · exact hy
          · have hy' : y ∈ (AtomProduct.eval I).leftQuotient [b] := hy
            rw [Language.mem_leftQuotient] at hy'
            have hyI : y ∈ AtomProduct.eval I :=
              isDownwardClosed_iff.mp (AtomProduct.isDownwardClosed_eval I)
                (List.sublist_cons_self b y) hy'
            exact ⟨[], Atom.nil_mem_eval (.star B), y, hyI, rfl⟩
        · intro y hy; exact Or.inl hy
      · rw [leftQuotient_atom_star_eq_zero hb, zero_mul, zero_add]
        rcases ih with h0 | ⟨I', hI', hEq⟩
        · exact Or.inl h0
        · exact Or.inr ⟨I', hI'.trans (List.suffix_cons _ _), hEq⟩

/-- Sharp Lemma `quotients of products` (`main.tex:730-761`): every left quotient `I / x` of a
product of atoms is either `0` or the language of a suffix product `I' <:+ I`. -/
theorem leftQuotient_atomProduct_eq_suffix (I : AtomProduct α) (x : List α) :
    (AtomProduct.eval I).leftQuotient x = 0 ∨
      ∃ I' : AtomProduct α, I' <:+ I ∧
        (AtomProduct.eval I).leftQuotient x = AtomProduct.eval I' := by
  induction x using List.reverseRecOn with
  | nil =>
    right
    exact ⟨I, List.suffix_refl I, by simp⟩
  | append_singleton x' b ih =>
    have hstep : (AtomProduct.eval I).leftQuotient (x' ++ [b]) =
        ((AtomProduct.eval I).leftQuotient x').leftQuotient [b] := by
      ext y; simp [Language.mem_leftQuotient, List.append_assoc]
    rw [hstep]
    rcases ih with h0 | ⟨I₁, hI₁, hEq₁⟩
    · left; rw [h0]; ext y; simp [Language.mem_leftQuotient]
    · rw [hEq₁]
      rcases leftQuotient_atomProduct_char_eq_suffix I₁ b with h0 | ⟨I₂, hI₂, hEq₂⟩
      · exact Or.inl h0
      · exact Or.inr ⟨I₂, hI₂.trans hI₁, hEq₂⟩

/-- Empty-quotient characterization in Lemma `quotients of products` (`main.tex:758`):
`0 ∈ quotientSet (AtomProduct.eval I) ↔ AtomProduct.eval I ≠ ⊤`. -/
theorem zero_mem_quotientSet_atomProduct_iff (I : AtomProduct α) :
    (0 : Language α) ∈ quotientSet (AtomProduct.eval I) ↔ AtomProduct.eval I ≠ ⊤ :=
  zero_mem_quotientSet_iff_of_isDownwardClosed (AtomProduct.isDownwardClosed_eval I)

/-- When `I` consists solely of letter atoms, every suffix product is a quotient of `I`
(exact equality case of Lemma `quotients of products`). -/
theorem quotientSet_letterProduct_eq (w : List α) :
    let I : AtomProduct α := w.map Atom.letter
    ∀ I' : AtomProduct α, I' <:+ I → AtomProduct.eval I' ∈ quotientSet (AtomProduct.eval I) := by
  intro I I' hI'
  have hIeval : ∀ u : List α,
      AtomProduct.eval (u.map Atom.letter) = downClosure ({u} : Language α) := by
    intro u
    induction u with
    | nil =>
      ext y; simp [Language.mem_one]
    | cons a u ih =>
      rw [List.map_cons, AtomProduct.eval_cons, ih, Atom.eval_letter]
      ext y
      rw [Language.mem_mul, mem_downClosure_singleton]
      constructor
      · rintro ⟨x₁, hx₁, x₂, hx₂, rfl⟩
        rw [Language.mem_add, Language.mem_one] at hx₁
        rw [mem_downClosure_singleton] at hx₂
        rcases hx₁ with ha | rfl
        · have ha' : x₁ = [a] := ha
          subst ha'; exact hx₂.cons_cons a
        · exact hx₂.cons a
      · intro hy
        cases hy with
        | cons _ h => exact ⟨[], Or.inr rfl, y, mem_downClosure_singleton.mpr h, rfl⟩
        | cons_cons _ h => exact ⟨[a], Or.inl rfl, _, mem_downClosure_singleton.mpr h, rfl⟩
  rcases hI' with ⟨P, hPI⟩
  have hI'_eq : I' = (w.drop P.length).map Atom.letter := by
    have hdrop := congrArg (List.drop P.length) hPI
    rw [List.drop_left, ← List.map_drop] at hdrop
    exact hdrop
  rw [hI'_eq, hIeval]
  refine mem_quotientSet.mpr ⟨w.take P.length, ?_⟩
  rw [hIeval]
  ext y
  rw [Language.mem_leftQuotient, mem_downClosure_singleton, mem_downClosure_singleton]
  have hw : w = w.take P.length ++ w.drop P.length := (List.take_append_drop P.length w).symm
  constructor
  · intro h
    conv_rhs at h => rw [hw]
    exact (List.append_sublist_append_left _).mp h
  · intro h
    conv_rhs => rw [hw]
    exact (List.Sublist.refl _).append h

/-- Case-1 counterexample to the converse inclusion in Lemma `quotients of products`
(`main.tex:730-734`): for the reduced product `I = {0}^* (1 + ε)` on `Fin 2`, the suffix product
`I' = 1 + ε` is NOT a left quotient of `I`. -/
theorem quotients_of_products_counterexample :
    let I : AtomProduct (Fin 2) := [.star {0}, .letter 1]
    let I' : AtomProduct (Fin 2) := [.letter 1]
    IsSuffixProduct I' I ∧ AtomProduct.eval I' ∉ quotientSet (AtomProduct.eval I) := by
  intro I I'
  refine ⟨List.suffix_cons _ _, ?_⟩
  intro hmem
  rcases mem_quotientSet.mp hmem with ⟨x, hx⟩
  by_cases h1 : (1 : Fin 2) ∈ x
  · have h1_in : ([1] : List (Fin 2)) ∈ AtomProduct.eval I' := by
      simp only [I', AtomProduct.eval_cons, AtomProduct.eval_nil, mul_one, Atom.eval_letter,
        Language.mem_add]
      exact Or.inl rfl
    rw [← hx, Language.mem_leftQuotient] at h1_in
    simp only [I, AtomProduct.eval_cons, AtomProduct.eval_nil, mul_one, Language.mem_mul,
      Atom.mem_eval_star, Atom.eval_letter, Language.mem_add, Language.mem_one] at h1_in
    rcases h1_in with ⟨u, hu, v, hv, huv⟩
    have hcnt : (x ++ [1]).count (1 : Fin 2) ≥ 2 := by
      rw [List.count_append, List.count_singleton_self]
      have : 1 ≤ x.count (1 : Fin 2) := List.count_pos_iff.mpr h1
      omega
    have hu1 : u.count (1 : Fin 2) = 0 := List.count_eq_zero.mpr fun h ↦ by
      have := hu 1 h; exact absurd this (by decide)
    have hv1 : v.count (1 : Fin 2) ≤ 1 := by
      rcases hv with h | rfl
      · have h' : v = [1] := h; subst h'; decide
      · decide
    have hsum : (x ++ [1]).count (1 : Fin 2) = u.count (1 : Fin 2) + v.count (1 : Fin 2) := by
      rw [← huv, List.count_append]
    omega
  · have h0_in : ([0] : List (Fin 2)) ∈ (AtomProduct.eval I).leftQuotient x := by
      rw [Language.mem_leftQuotient]
      simp only [I, AtomProduct.eval_cons, AtomProduct.eval_nil, mul_one, Language.mem_mul,
        Atom.mem_eval_star, Atom.eval_letter, Language.mem_add, Language.mem_one]
      refine ⟨x ++ [0], fun c hc ↦ ?_, [], Or.inr rfl, by simp⟩
      rcases List.mem_append.mp hc with hcx | hc0
      · fin_cases c
        · exact Set.mem_singleton 0
        · exact absurd hcx h1
      · rw [List.mem_singleton.mp hc0]; exact Set.mem_singleton 0
    rw [hx] at h0_in
    simp only [I', AtomProduct.eval_cons, AtomProduct.eval_nil, mul_one, Atom.eval_letter,
      Language.mem_add, Language.mem_one] at h0_in
    rcases h0_in with h | h
    · have h' : ([0] : List (Fin 2)) = [1] := h; cases h'
    · cases h

/-- Corollary `two_quotients_for_ideals` (`main.tex:763-767`): the left quotients of a product
of atoms are linearly ordered under inclusion. -/
theorem two_quotients_for_ideals (I : AtomProduct α) {R₁ R₂ : Language α}
    (h₁ : R₁ ∈ quotientSet (AtomProduct.eval I)) (h₂ : R₂ ∈ quotientSet (AtomProduct.eval I)) :
    R₁ ≤ R₂ ∨ R₂ ≤ R₁ := by
  rcases mem_quotientSet.mp h₁ with ⟨x₁, rfl⟩
  rcases mem_quotientSet.mp h₂ with ⟨x₂, rfl⟩
  rcases leftQuotient_atomProduct_eq_suffix I x₁ with h0 | ⟨I₁, hI₁, hEq₁⟩
  · left; rw [h0]; exact bot_le
  · rcases leftQuotient_atomProduct_eq_suffix I x₂ with h0 | ⟨I₂, hI₂, hEq₂⟩
    · right; rw [h0]; exact bot_le
    · rw [hEq₁, hEq₂]
      rcases hI₁ with ⟨P₁, hP₁⟩
      rcases hI₂ with ⟨P₂, hP₂⟩
      by_cases hle : P₂.length ≤ P₁.length
      · left
        have hsuf : I₁ <:+ I₂ := by
          refine ⟨P₁.drop P₂.length, ?_⟩
          have hdrop := congrArg (List.drop P₂.length) (hP₁.trans hP₂.symm)
          rw [List.drop_append_of_le_length hle, List.drop_left] at hdrop
          exact hdrop
        exact AtomProduct.eval_le_of_isSuffix hsuf
      · right
        have hsuf : I₂ <:+ I₁ := by
          refine ⟨P₂.drop P₁.length, ?_⟩
          have hdrop := congrArg (List.drop P₁.length) (hP₂.trans hP₁.symm)
          rw [List.drop_append_of_le_length (by omega), List.drop_left] at hdrop
          exact hdrop
        exact AtomProduct.eval_le_of_isSuffix hsuf

/-! ### Quotient rules for singular downward-closed substitutions (`main.tex:771-846`) -/

/-- Proposition `calcul_residu_subst_down` (`main.tex:817-846`), empty word:
`ρ(L) / [] = ρ(L)`. -/
theorem leftQuotient_singleSubst_nil [DecidableEq α] (a : α) (K L : Language α) :
    (singleSubst a K L).leftQuotient [] = singleSubst a K L := by
  simp

/-- Proposition `calcul_residu_subst_down` (`main.tex:817-846`): for downward-closed `L`
(and any `K`),
- `(L^{a ← K}) / [b] = (L / [b])^{a ← K} + (K / [b]) * (L / [a])^{a ← K}` when `b ≠ a`,
- `(L^{a ← K}) / [a] = (K / [a]) * (L / [a])^{a ← K}`. -/
theorem leftQuotient_singleSubst_char [DecidableEq α] {L K : Language α}
    (hL : IsDownwardClosed L) (a b : α) :
    (singleSubst a K L).leftQuotient [b] =
      if b = a then K.leftQuotient [a] * singleSubst a K (L.leftQuotient [a])
      else singleSubst a K (L.leftQuotient [b]) +
        K.leftQuotient [b] * singleSubst a K (L.leftQuotient [a]) := by
  let ρ : α → Language α := fun c ↦ if c = a then K else {[c]}
  have hfwd : ∀ (u : List α), u ∈ L → ∀ y : List α, b :: y ∈ substWord ρ u →
      (b ≠ a ∧ y ∈ singleSubst a K (L.leftQuotient [b])) ∨
        y ∈ K.leftQuotient [b] * singleSubst a K (L.leftQuotient [a]) := by
    intro u
    induction u with
    | nil =>
      intro _ y hy
      simp [Language.mem_one] at hy
    | cons c u' ih =>
      intro hcu y hy
      rw [substWord_cons, Language.mem_mul] at hy
      rcases hy with ⟨p, hp, q, hq, hpq⟩
      cases p with
      | nil =>
        rw [List.nil_append] at hpq
        have hu' : u' ∈ L := isDownwardClosed_iff.mp hL (List.sublist_cons_self c u') hcu
        exact ih hu' y (hpq ▸ hq)
      | cons d p' =>
        rw [List.cons_append] at hpq
        rcases List.cons.inj hpq with ⟨rfl, rfl⟩
        by_cases hca : c = a
        · subst hca
          right
          refine Language.mem_mul.mpr ⟨p', ?_, q, ?_, rfl⟩
          · rw [Language.mem_leftQuotient]
            simpa [ρ] using hp
          · refine mem_singleSubst.mpr ⟨u', ?_, hq⟩
            rw [Language.mem_leftQuotient]
            exact hcu
        · simp only [ρ, hca, ↓reduceIte] at hp
          have hp' : d :: p' = [c] := hp
          rcases List.cons.inj hp' with ⟨rfl, rfl⟩
          left
          refine ⟨hca, mem_singleSubst.mpr ⟨u', ?_, ?_⟩⟩
          · rw [Language.mem_leftQuotient]; exact hcu
          · simpa using hq
  ext y
  rw [Language.mem_leftQuotient]
  split_ifs with hba
  · subst hba
    constructor
    · intro hy
      rcases mem_singleSubst.mp hy with ⟨u, hu, hyu⟩
      rcases hfwd u hu y hyu with ⟨hne, _⟩ | hK
      · exact absurd rfl hne
      · exact hK
    · intro hy
      rcases Language.mem_mul.mp hy with ⟨p', hp', q, hq, rfl⟩
      rcases mem_singleSubst.mp hq with ⟨u', hu', hqu'⟩
      have hu'L : b :: u' ∈ L := by rwa [Language.mem_leftQuotient] at hu'
      have hp'K : b :: p' ∈ K := by rwa [Language.mem_leftQuotient] at hp'
      refine mem_singleSubst.mpr ⟨b :: u', hu'L, ?_⟩
      rw [substWord_cons, Language.mem_mul]
      exact ⟨b :: p', by simpa using hp'K, q, hqu', rfl⟩
  · rw [Language.mem_add]
    constructor
    · intro hy
      rcases mem_singleSubst.mp hy with ⟨u, hu, hyu⟩
      rcases hfwd u hu y hyu with ⟨-, hB⟩ | hK
      · exact Or.inl hB
      · exact Or.inr hK
    · rintro (hB | hK)
      · rcases mem_singleSubst.mp hB with ⟨u', hu', hyu'⟩
        have hu'L : b :: u' ∈ L := by rwa [Language.mem_leftQuotient] at hu'
        refine mem_singleSubst.mpr ⟨b :: u', hu'L, ?_⟩
        rw [substWord_cons, Language.mem_mul]
        exact ⟨[b], by simp [hba], y, hyu', rfl⟩
      · rcases Language.mem_mul.mp hK with ⟨p', hp', q, hq, rfl⟩
        rcases mem_singleSubst.mp hq with ⟨u', hu', hqu'⟩
        have hu'L : a :: u' ∈ L := by rwa [Language.mem_leftQuotient] at hu'
        have hp'K : b :: p' ∈ K := by rwa [Language.mem_leftQuotient] at hp'
        refine mem_singleSubst.mpr ⟨a :: u', hu'L, ?_⟩
        rw [substWord_cons, Language.mem_mul]
        exact ⟨b :: p', by simpa using hp'K, q, hqu', rfl⟩

/-- Lemma `quotients of quotient on ideals` (`main.tex:771-811`): specialization of
`leftQuotient_singleSubst_char` to any product of atoms `I`. -/
theorem leftQuotient_singleSubst_atomProduct_char [DecidableEq α] (I : AtomProduct α)
    (K : Language α) (a b : α) :
    (singleSubst a K (AtomProduct.eval I)).leftQuotient [b] =
      if b = a then K.leftQuotient [a] * singleSubst a K ((AtomProduct.eval I).leftQuotient [a])
      else singleSubst a K ((AtomProduct.eval I).leftQuotient [b]) +
        K.leftQuotient [b] * singleSubst a K ((AtomProduct.eval I).leftQuotient [a]) :=
  leftQuotient_singleSubst_char (AtomProduct.isDownwardClosed_eval I) a b

end Papers.arxiv_2407_10355

end
