module

/- Source paper attribution (adapted work):
Title: Field Knowledge as a Dual to Distributed Knowledge: A Characterization by Weighted Modal
Logic
Authors: Xiaolong Liang, Yì N. Wáng
Source: arXiv:2407.00687 (v1), https://arxiv.org/abs/2407.00687v1
Published in: Liao et al. (eds.) Fourth International Workshop on Logics for New-Generation
Artificial Intelligence (LNGAI 2024), pp. 9--31, College Publications, 2024.
Copyright: Copyright (c) 2024 Xiaolong Liang, Yì N. Wáng
License: Creative Commons Attribution 4.0 International (CC BY 4.0)
License URL: https://creativecommons.org/licenses/by/4.0/
Legal code: https://creativecommons.org/licenses/by/4.0/legalcode
Disclaimer of warranties: Provided as-is without warranties (see Section 5 of CC BY 4.0).
Adaptation notice: AI-generated Lean 4 formalization adapted from the source preprint.
Non-endorsement: The original authors do not endorse this adapted work.
See README.md. -/

public import Papers.arxiv_2407_00687.SyntaxSemantics
import Mathlib.Tactic.FinCases

/-!
# Relative Expressive Power of the Eight Epistemic Languages

Comparative expressive power of the eight group epistemic languages (`EL` through `ELCDF`)
over weighted similarity models, covering both the single-agent case (`|Ag| = 1`, where
distributed and field knowledge collapse to individual knowledge while common knowledge remains
strictly stronger) and the multi-agent case (`|Ag| ≥ 2`, where `C_G`, `D_G`, and `F_G` are
pairwise incomparable and form a strict Boolean cube of expressive power).

## Main declarations

* `Papers.arxiv_2407_00687.IsAtLeastAsExpressiveAs`,
  `Papers.arxiv_2407_00687.IsEquallyExpressive`,
  `Papers.arxiv_2407_00687.IsStrictlyLessExpressive`,
  `Papers.arxiv_2407_00687.IsExpressivelyIncomparable`: relative expressive power preorder,
  equivalence, strict order, and incomparability over `SimilarityModel`.
* `Papers.arxiv_2407_00687.elimDFToEL`: syntactic elimination of `D_G` and `F_G` in favor of
  `K_{a₀}` over a subsingleton agent type.
* `Papers.arxiv_2407_00687.lemma_exp1_part1`, `Papers.arxiv_2407_00687.lemma_exp1_part2`,
  `Papers.arxiv_2407_00687.lemma_exp1_part3`, `Papers.arxiv_2407_00687.lemma_exp1`:
  expressivity hierarchy for `|Ag| = 1`.
* `Papers.arxiv_2407_00687.lemma_exp2_part1`, `Papers.arxiv_2407_00687.lemma_exp2_part2`,
  `Papers.arxiv_2407_00687.lemma_exp2_part3`, `Papers.arxiv_2407_00687.lemma_exp2`:
  non-reducibility separations between `C_G`, `D_G`, and `F_G` for `|Ag| ≥ 2`.
* `Papers.arxiv_2407_00687.corollary_exp_part1`--`corollary_exp_part8`,
  `Papers.arxiv_2407_00687.corollary_exp`: complete Boolean cube of strict inclusions and
  incomparabilities for `|Ag| ≥ 2`.

## Source correspondence

* Section 2.3 (`\label{sec:expressivity}`, `main.tex` lines 384--421) and Appendix A
  (`\label{sec:app-exp}`, lines 731--812): `IsAtLeastAsExpressiveAs`, `IsEquallyExpressive`,
  `IsStrictlyLessExpressive`, `IsExpressivelyIncomparable`, `lemma_exp1`, `lemma_exp2`, and
  `corollary_exp`.
-/

@[expose] public section

namespace Papers.arxiv_2407_00687

/-! ### Expressive Power Preorder, Equivalence, Strict Order, and Incomparability -/

/-- `L₂` is at least as expressive as `L₁` (`L₁ ≼ L₂`) across similarity models at state/ability
universes `(w, w')` (van Ditmarsch, van der Hoek, and Kooi, Definition 8.2): every `L₁`-formula
has a semantically equivalent `L₂`-formula. -/
def IsAtLeastAsExpressiveAs.{u, v, w, w'} (PropVar : Type u) (Ag : Type v)
    (L₁ L₂ : Language) : Prop :=
  ∀ φ : LFormula L₁ PropVar Ag, ∃ ψ : LFormula L₂ PropVar Ag,
    ∀ (M : SimilarityModel.{u, v, w, w'} PropVar Ag) (s : M.World),
      M.Satisfies s φ.1 ↔ M.Satisfies s ψ.1

/-- `L₁` and `L₂` are equally expressive (`L₁ ≡ L₂`, i.e. `L₁ ≼ L₂` and `L₂ ≼ L₁`). -/
def IsEquallyExpressive.{u, v, w, w'} (PropVar : Type u) (Ag : Type v)
    (L₁ L₂ : Language) : Prop :=
  IsAtLeastAsExpressiveAs.{u, v, w, w'} PropVar Ag L₁ L₂ ∧
    IsAtLeastAsExpressiveAs.{u, v, w, w'} PropVar Ag L₂ L₁

/-- `L₁` is strictly less expressive than `L₂` (`L₁ ≺ L₂`, i.e. `L₁ ≼ L₂` and `¬ L₂ ≼ L₁`). -/
def IsStrictlyLessExpressive.{u, v, w, w'} (PropVar : Type u) (Ag : Type v)
    (L₁ L₂ : Language) : Prop :=
  IsAtLeastAsExpressiveAs.{u, v, w, w'} PropVar Ag L₁ L₂ ∧
    ¬ IsAtLeastAsExpressiveAs.{u, v, w, w'} PropVar Ag L₂ L₁

/-- `L₁` and `L₂` are expressively incomparable (`¬ L₁ ≼ L₂` and `¬ L₂ ≼ L₁`). -/
def IsExpressivelyIncomparable.{u, v, w, w'} (PropVar : Type u) (Ag : Type v)
    (L₁ L₂ : Language) : Prop :=
  ¬ IsAtLeastAsExpressiveAs.{u, v, w, w'} PropVar Ag L₁ L₂ ∧
    ¬ IsAtLeastAsExpressiveAs.{u, v, w, w'} PropVar Ag L₂ L₁

section PreorderAPI

universe u v w w'
variable {PropVar : Type u} {Ag : Type v}

theorem isAtLeastAsExpressiveAs_def (L₁ L₂ : Language) :
    IsAtLeastAsExpressiveAs.{u, v, w, w'} PropVar Ag L₁ L₂ =
      (∀ φ : LFormula L₁ PropVar Ag, ∃ ψ : LFormula L₂ PropVar Ag,
        ∀ (M : SimilarityModel.{u, v, w, w'} PropVar Ag) (s : M.World),
          M.Satisfies s φ.1 ↔ M.Satisfies s ψ.1) := rfl
@[simp, grind =] theorem isAtLeastAsExpressiveAs_iff (L₁ L₂ : Language) :
    IsAtLeastAsExpressiveAs.{u, v, w, w'} PropVar Ag L₁ L₂ ↔
      ∀ φ : LFormula L₁ PropVar Ag, ∃ ψ : LFormula L₂ PropVar Ag,
        ∀ (M : SimilarityModel.{u, v, w, w'} PropVar Ag) (s : M.World),
          M.Satisfies s φ.1 ↔ M.Satisfies s ψ.1 := Iff.rfl
theorem isEquallyExpressive_def (L₁ L₂ : Language) :
    IsEquallyExpressive.{u, v, w, w'} PropVar Ag L₁ L₂ =
      (IsAtLeastAsExpressiveAs.{u, v, w, w'} PropVar Ag L₁ L₂ ∧
        IsAtLeastAsExpressiveAs.{u, v, w, w'} PropVar Ag L₂ L₁) := rfl
@[simp, grind =] theorem isEquallyExpressive_iff (L₁ L₂ : Language) :
    IsEquallyExpressive.{u, v, w, w'} PropVar Ag L₁ L₂ ↔
      IsAtLeastAsExpressiveAs.{u, v, w, w'} PropVar Ag L₁ L₂ ∧
        IsAtLeastAsExpressiveAs.{u, v, w, w'} PropVar Ag L₂ L₁ := Iff.rfl
theorem isStrictlyLessExpressive_def (L₁ L₂ : Language) :
    IsStrictlyLessExpressive.{u, v, w, w'} PropVar Ag L₁ L₂ =
      (IsAtLeastAsExpressiveAs.{u, v, w, w'} PropVar Ag L₁ L₂ ∧
        ¬ IsAtLeastAsExpressiveAs.{u, v, w, w'} PropVar Ag L₂ L₁) := rfl
@[simp, grind =] theorem isStrictlyLessExpressive_iff (L₁ L₂ : Language) :
    IsStrictlyLessExpressive.{u, v, w, w'} PropVar Ag L₁ L₂ ↔
      IsAtLeastAsExpressiveAs.{u, v, w, w'} PropVar Ag L₁ L₂ ∧
        ¬ IsAtLeastAsExpressiveAs.{u, v, w, w'} PropVar Ag L₂ L₁ := Iff.rfl
theorem isExpressivelyIncomparable_def (L₁ L₂ : Language) :
    IsExpressivelyIncomparable.{u, v, w, w'} PropVar Ag L₁ L₂ =
      (¬ IsAtLeastAsExpressiveAs.{u, v, w, w'} PropVar Ag L₁ L₂ ∧
        ¬ IsAtLeastAsExpressiveAs.{u, v, w, w'} PropVar Ag L₂ L₁) := rfl
@[simp, grind =] theorem isExpressivelyIncomparable_iff (L₁ L₂ : Language) :
    IsExpressivelyIncomparable.{u, v, w, w'} PropVar Ag L₁ L₂ ↔
      ¬ IsAtLeastAsExpressiveAs.{u, v, w, w'} PropVar Ag L₁ L₂ ∧
        ¬ IsAtLeastAsExpressiveAs.{u, v, w, w'} PropVar Ag L₂ L₁ := Iff.rfl

/-- Reflexivity of expressive power (`L ≼ L`). -/
theorem isAtLeastAsExpressiveAs_refl (L : Language) :
    IsAtLeastAsExpressiveAs.{u, v, w, w'} PropVar Ag L L := fun φ ↦ ⟨φ, fun _ _ ↦ Iff.rfl⟩

/-- Transitivity of expressive power (`L₁ ≼ L₂ → L₂ ≼ L₃ → L₁ ≼ L₃`). -/
theorem isAtLeastAsExpressiveAs_trans {L₁ L₂ L₃ : Language}
    (h₁₂ : IsAtLeastAsExpressiveAs.{u, v, w, w'} PropVar Ag L₁ L₂)
    (h₂₃ : IsAtLeastAsExpressiveAs.{u, v, w, w'} PropVar Ag L₂ L₃) :
    IsAtLeastAsExpressiveAs.{u, v, w, w'} PropVar Ag L₁ L₃ := fun φ ↦ by
  rcases h₁₂ φ with ⟨ψ, hφψ⟩; rcases h₂₃ ψ with ⟨χ, hψχ⟩
  exact ⟨χ, fun M s ↦ (hφψ M s).trans (hψχ M s)⟩

/-- Syntactic inclusion `L₁ ≤ L₂` implies `L₁ ≼ L₂`. -/
theorem isAtLeastAsExpressiveAs_of_le {L₁ L₂ : Language} (h : L₁ ≤ L₂) :
    IsAtLeastAsExpressiveAs.{u, v, w, w'} PropVar Ag L₁ L₂ :=
  fun φ ↦ ⟨LFormula.castLE h φ, fun _ _ ↦ Iff.rfl⟩

/-- Monotonicity of non-reducibility: `L₁ ≤ L₁'`, `L₂' ≤ L₂`, and `¬ L₁ ≼ L₂` yield
`¬ L₁' ≼ L₂'`. -/
theorem not_isAtLeastAsExpressiveAs_of_le_of_le {L₁ L₁' L₂' L₂ : Language}
    (h₁ : L₁ ≤ L₁') (h₂ : L₂' ≤ L₂)
    (h : ¬ IsAtLeastAsExpressiveAs.{u, v, w, w'} PropVar Ag L₁ L₂) :
    ¬ IsAtLeastAsExpressiveAs.{u, v, w, w'} PropVar Ag L₁' L₂' :=
  fun h' ↦ h (isAtLeastAsExpressiveAs_trans (isAtLeastAsExpressiveAs_of_le h₁)
    (isAtLeastAsExpressiveAs_trans h' (isAtLeastAsExpressiveAs_of_le h₂)))

/-- Reflexivity of expressive equivalence (`L ≡ L`). -/
theorem isEquallyExpressive_refl (L : Language) :
    IsEquallyExpressive.{u, v, w, w'} PropVar Ag L L :=
  ⟨isAtLeastAsExpressiveAs_refl L, isAtLeastAsExpressiveAs_refl L⟩

/-- Symmetry of expressive equivalence (`L₁ ≡ L₂ → L₂ ≡ L₁`). -/
theorem isEquallyExpressive_symm {L₁ L₂ : Language}
    (h : IsEquallyExpressive.{u, v, w, w'} PropVar Ag L₁ L₂) :
    IsEquallyExpressive.{u, v, w, w'} PropVar Ag L₂ L₁ := ⟨h.2, h.1⟩

/-- Transitivity of expressive equivalence (`L₁ ≡ L₂ → L₂ ≡ L₃ → L₁ ≡ L₃`). -/
theorem isEquallyExpressive_trans {L₁ L₂ L₃ : Language}
    (h₁₂ : IsEquallyExpressive.{u, v, w, w'} PropVar Ag L₁ L₂)
    (h₂₃ : IsEquallyExpressive.{u, v, w, w'} PropVar Ag L₂ L₃) :
    IsEquallyExpressive.{u, v, w, w'} PropVar Ag L₁ L₃ :=
  ⟨isAtLeastAsExpressiveAs_trans h₁₂.1 h₂₃.1, isAtLeastAsExpressiveAs_trans h₂₃.2 h₁₂.2⟩

/-- Expressive equivalence transfers across `IsStrictlyLessExpressive` on the left. -/
theorem isStrictlyLessExpressive_of_eq_of_lt {L₁ L₂ L₃ : Language}
    (h₁₂ : IsEquallyExpressive.{u, v, w, w'} PropVar Ag L₁ L₂)
    (h₂₃ : IsStrictlyLessExpressive.{u, v, w, w'} PropVar Ag L₂ L₃) :
    IsStrictlyLessExpressive.{u, v, w, w'} PropVar Ag L₁ L₃ :=
  ⟨isAtLeastAsExpressiveAs_trans h₁₂.1 h₂₃.1,
    fun h₃₁ ↦ h₂₃.2 (isAtLeastAsExpressiveAs_trans h₃₁ h₁₂.1)⟩

/-- Expressive equivalence transfers across `IsStrictlyLessExpressive` on the right. -/
theorem isStrictlyLessExpressive_of_lt_of_eq {L₁ L₂ L₃ : Language}
    (h₁₂ : IsStrictlyLessExpressive.{u, v, w, w'} PropVar Ag L₁ L₂)
    (h₂₃ : IsEquallyExpressive.{u, v, w, w'} PropVar Ag L₂ L₃) :
    IsStrictlyLessExpressive.{u, v, w, w'} PropVar Ag L₁ L₃ :=
  ⟨isAtLeastAsExpressiveAs_trans h₁₂.1 h₂₃.1,
    fun h₃₁ ↦ h₁₂.2 (isAtLeastAsExpressiveAs_trans h₂₃.1 h₃₁)⟩

/-- Symmetry of expressive incomparability. -/
theorem isExpressivelyIncomparable_symm {L₁ L₂ : Language}
    (h : IsExpressivelyIncomparable.{u, v, w, w'} PropVar Ag L₁ L₂) :
    IsExpressivelyIncomparable.{u, v, w, w'} PropVar Ag L₂ L₁ := ⟨h.2, h.1⟩

private lemma isStrictlyLessExpressive_of_le_of_not {L₁ L₂ : Language}
    (hle : L₁ ≤ L₂) (hn : ¬ IsAtLeastAsExpressiveAs.{u, v, w, w'} PropVar Ag L₂ L₁) :
    IsStrictlyLessExpressive.{u, v, w, w'} PropVar Ag L₁ L₂ :=
  ⟨isAtLeastAsExpressiveAs_of_le hle, hn⟩

end PreorderAPI

/-! ### Lemma A.1: Expressivity Hierarchy When `|Ag| = 1` -/

/-- Recursive translation eliminating distributed and field knowledge operators `D_G` and `F_G`
in favor of `K_{a₀}` when `Ag` has a unique agent `a₀`. -/
def elimDFToEL {PropVar Ag : Type*} (a₀ : Ag) : Formula PropVar Ag → Formula PropVar Ag
  | .var p => .var p
  | .neg φ => .neg (elimDFToEL a₀ φ)
  | .imp φ ψ => .imp (elimDFToEL a₀ φ) (elimDFToEL a₀ ψ)
  | .know a φ => .know a (elimDFToEL a₀ φ)
  | .common G φ => .common G (elimDFToEL a₀ φ)
  | .dist _ φ => .know a₀ (elimDFToEL a₀ φ)
  | .field _ φ => .know a₀ (elimDFToEL a₀ φ)

@[simp, grind =] theorem elimDFToEL_var {PropVar Ag : Type*} (a₀ : Ag) (p : PropVar) :
    elimDFToEL a₀ (.var p) = .var p := rfl
@[simp, grind =] theorem elimDFToEL_neg {PropVar Ag : Type*} (a₀ : Ag) (φ : Formula PropVar Ag) :
    elimDFToEL a₀ (.neg φ) = .neg (elimDFToEL a₀ φ) := rfl
@[simp, grind =] theorem elimDFToEL_imp {PropVar Ag : Type*} (a₀ : Ag)
    (φ ψ : Formula PropVar Ag) :
    elimDFToEL a₀ (.imp φ ψ) = .imp (elimDFToEL a₀ φ) (elimDFToEL a₀ ψ) := rfl
@[simp, grind =] theorem elimDFToEL_know {PropVar Ag : Type*} (a₀ a : Ag)
    (φ : Formula PropVar Ag) : elimDFToEL a₀ (.know a φ) = .know a (elimDFToEL a₀ φ) := rfl
@[simp, grind =] theorem elimDFToEL_common {PropVar Ag : Type*} (a₀ : Ag) (G : Group Ag)
    (φ : Formula PropVar Ag) : elimDFToEL a₀ (.common G φ) = .common G (elimDFToEL a₀ φ) := rfl
@[simp, grind =] theorem elimDFToEL_dist {PropVar Ag : Type*} (a₀ : Ag) (G : Group Ag)
    (φ : Formula PropVar Ag) : elimDFToEL a₀ (.dist G φ) = .know a₀ (elimDFToEL a₀ φ) := rfl
@[simp, grind =] theorem elimDFToEL_field {PropVar Ag : Type*} (a₀ : Ag) (G : Group Ag)
    (φ : Formula PropVar Ag) : elimDFToEL a₀ (.field G φ) = .know a₀ (elimDFToEL a₀ φ) := rfl

private def dropDF (L : Language) : Language := ⟨L.hasC, false, false⟩

private lemma inLanguage_elimDFToEL {PropVar Ag : Type*} (a₀ : Ag) (L : Language)
    {φ : Formula PropVar Ag} (hφ : φ.inLanguage L = true) :
    (elimDFToEL a₀ φ).inLanguage (dropDF L) = true := by
  induction φ with
  | var _ => rfl
  | neg _ ih => exact ih hφ
  | imp _ _ ihφ ihψ =>
    simp only [Formula.inLanguage_imp, Bool.and_eq_true] at hφ; simp [ihφ hφ.1, ihψ hφ.2]
  | know _ _ ih => exact ih hφ
  | common _ _ ih =>
    simp only [Formula.inLanguage_common, Bool.and_eq_true] at hφ
    simpa [dropDF, hφ.1] using ih hφ.2
  | dist _ _ ih | field _ _ ih =>
    simp only [Formula.inLanguage_dist, Formula.inLanguage_field, Bool.and_eq_true] at hφ
    simp [ih hφ.2]

/-- Over a subsingleton agent type, `elimDFToEL a₀` preserves satisfaction in every similarity
model. -/
theorem satisfies_elimDFToEL {PropVar : Type*} {Ag : Type*} [Subsingleton Ag]
    (M : SimilarityModel PropVar Ag) (a₀ : Ag) (φ : Formula PropVar Ag) :
    ∀ s : M.World, M.Satisfies s (elimDFToEL a₀ φ) ↔ M.Satisfies s φ := by
  induction φ with
  | var _ => intro _; rfl
  | neg _ ih => intro s; simp [ih s]
  | imp _ _ ihφ ihψ => intro s; simp [ihφ s, ihψ s]
  | know a _ ih =>
    intro s; simp only [elimDFToEL_know, M.satisfies_know]
    exact forall_congr' fun t ↦ imp_congr_right fun _ ↦ ih t
  | common G _ ih =>
    intro s; simp only [elimDFToEL_common, M.satisfies_common_iff_transGen]
    exact forall_congr' fun t ↦ imp_congr_right fun _ ↦ ih t
  | dist G _ ih =>
    intro s; rw [Group.eq_singleton_of_subsingleton G a₀]
    simp only [elimDFToEL_dist, M.satisfies_know, M.satisfies_dist, M.distCap_singleton]
    exact forall_congr' fun t ↦ imp_congr_right fun _ ↦ ih t
  | field G _ ih =>
    intro s; rw [Group.eq_singleton_of_subsingleton G a₀]
    simp only [elimDFToEL_field, M.satisfies_know, M.satisfies_field, M.fieldCap_singleton]
    exact forall_congr' fun t ↦ imp_congr_right fun _ ↦ ih t

private theorem isEquallyExpressive_dropDF.{u, v, w, w'} {PropVar : Type u} {Ag : Type v}
    [Nonempty Ag] [Subsingleton Ag] (L : Language) :
    IsEquallyExpressive.{u, v, w, w'} PropVar Ag L (dropDF L) := by
  obtain ⟨a₀⟩ := ‹Nonempty Ag›
  refine ⟨fun φ ↦ ⟨⟨elimDFToEL a₀ φ.1, inLanguage_elimDFToEL a₀ L φ.2⟩,
      fun M s ↦ (satisfies_elimDFToEL M a₀ φ.1 s).symm⟩,
    isAtLeastAsExpressiveAs_of_le (by simp [dropDF])⟩

/-- **Lemma A.1, Clause 1**: when `|Ag| = 1`, `EL ≡ ELD ≡ ELF ≡ ELDF`. -/
theorem lemma_exp1_part1.{u, v, w, w'} (PropVar : Type u) (Ag : Type v)
    [Nonempty Ag] [Subsingleton Ag] :
    IsEquallyExpressive.{u, v, w, w'} PropVar Ag langEL langELD ∧
      IsEquallyExpressive.{u, v, w, w'} PropVar Ag langEL langELF ∧
      IsEquallyExpressive.{u, v, w, w'} PropVar Ag langEL langELDF ∧
      IsEquallyExpressive.{u, v, w, w'} PropVar Ag langELD langELF ∧
      IsEquallyExpressive.{u, v, w, w'} PropVar Ag langELD langELDF ∧
      IsEquallyExpressive.{u, v, w, w'} PropVar Ag langELF langELDF := by
  have hD := isEquallyExpressive_symm (isEquallyExpressive_dropDF.{u, v, w, w'}
    (PropVar := PropVar) (Ag := Ag) langELD)
  have hF := isEquallyExpressive_symm (isEquallyExpressive_dropDF.{u, v, w, w'}
    (PropVar := PropVar) (Ag := Ag) langELF)
  have hDF := isEquallyExpressive_symm (isEquallyExpressive_dropDF.{u, v, w, w'}
    (PropVar := PropVar) (Ag := Ag) langELDF)
  exact ⟨hD, hF, hDF, isEquallyExpressive_trans (isEquallyExpressive_symm hD) hF,
    isEquallyExpressive_trans (isEquallyExpressive_symm hD) hDF,
    isEquallyExpressive_trans (isEquallyExpressive_symm hF) hDF⟩

/-- **Lemma A.1, Clause 2**: when `|Ag| = 1`,
`ELC ≡ ELCD ≡ ELCF ≡ ELCDF`. -/
theorem lemma_exp1_part2.{u, v, w, w'} (PropVar : Type u) (Ag : Type v)
    [Nonempty Ag] [Subsingleton Ag] :
    IsEquallyExpressive.{u, v, w, w'} PropVar Ag langELC langELCD ∧
      IsEquallyExpressive.{u, v, w, w'} PropVar Ag langELC langELCF ∧
      IsEquallyExpressive.{u, v, w, w'} PropVar Ag langELC langELCDF ∧
      IsEquallyExpressive.{u, v, w, w'} PropVar Ag langELCD langELCF ∧
      IsEquallyExpressive.{u, v, w, w'} PropVar Ag langELCD langELCDF ∧
      IsEquallyExpressive.{u, v, w, w'} PropVar Ag langELCF langELCDF := by
  have hCD := isEquallyExpressive_symm (isEquallyExpressive_dropDF.{u, v, w, w'}
    (PropVar := PropVar) (Ag := Ag) langELCD)
  have hCF := isEquallyExpressive_symm (isEquallyExpressive_dropDF.{u, v, w, w'}
    (PropVar := PropVar) (Ag := Ag) langELCF)
  have hCDF := isEquallyExpressive_symm (isEquallyExpressive_dropDF.{u, v, w, w'}
    (PropVar := PropVar) (Ag := Ag) langELCDF)
  exact ⟨hCD, hCF, hCDF, isEquallyExpressive_trans (isEquallyExpressive_symm hCD) hCF,
    isEquallyExpressive_trans (isEquallyExpressive_symm hCD) hCDF,
    isEquallyExpressive_trans (isEquallyExpressive_symm hCF) hCDF⟩

/-! #### Chain Models Separating `ELC` from `ELDF` -/

private def chainEdge (k : ℕ) (i j : Fin (k + 2)) : Set (Fin 2) :=
  if i = j then Set.univ
  else if i.val + 1 = j.val ∨ j.val + 1 = i.val then {0}
  else ∅

private abbrev chainModel.{u, v} {PropVar : Type u} {Ag : Type v} (k : ℕ)
    (v : Fin (k + 2) → Set PropVar) : SimilarityModel.{u, v, 0, 0} PropVar Ag where
  World := Fin (k + 2)
  world_nonempty := ⟨⟨0, Nat.zero_lt_succ _⟩⟩
  Ability := Fin 2
  edge := chainEdge k
  cap _ := {0}
  val := v
  positivity i j h := by
    by_contra hij; simp only [chainEdge, hij, ↓reduceIte] at h
    split_ifs at h
    · have hm : (1 : Fin 2) ∈ ({0} : Set (Fin 2)) := h.symm ▸ trivial; simp at hm
    · have hm : (1 : Fin 2) ∈ (∅ : Set (Fin 2)) := h.symm ▸ trivial; simp at hm
  symm _ _ := by simp only [chainEdge, eq_comm, or_comm]

private abbrev chainAll.{u, v} {PropVar : Type u} {Ag : Type v} (k : ℕ) (p₀ : PropVar) :=
  chainModel.{u, v} (Ag := Ag) k fun _ ↦ {p₀}

private abbrev chainTrunc.{u, v} {PropVar : Type u} {Ag : Type v} (k : ℕ) (p₀ : PropVar) :=
  chainModel.{u, v} (Ag := Ag) k fun i ↦ if i.val ≤ k then {p₀} else ∅

private lemma chainEdge_step (k : ℕ) {i j : Fin (k + 2)}
    (h : ({0} : Set (Fin 2)) ⊆ chainEdge k i j) : j.val ≤ i.val + 1 := by
  simp only [chainEdge] at h; split_ifs at h with heq _
  · subst heq; omega
  · omega
  · have h0 : (0 : Fin 2) ∈ (∅ : Set (Fin 2)) := h (Set.mem_singleton 0); simp at h0

private lemma chainTrunc_transGen_zero.{u, v} {PropVar : Type u} {Ag : Type v}
    (k : ℕ) (p₀ : PropVar) (a₀ : Ag) :
    ∀ (n : ℕ) (hn : n ≤ k),
      Relation.TransGen ((chainTrunc.{u, v} (Ag := Ag) k p₀).groupStep (Group.singleton a₀))
        ⟨0, Nat.zero_lt_succ _⟩ ⟨n + 1, by omega⟩
  | 0, _ => Relation.TransGen.single
      ⟨a₀, Group.mem_singleton_iff.mpr rfl, by simp [chainTrunc, chainEdge]⟩
  | n + 1, hn => Relation.TransGen.tail (chainTrunc_transGen_zero k p₀ a₀ n (by omega))
      ⟨a₀, Group.mem_singleton_iff.mpr rfl, by simp [chainTrunc, chainEdge]⟩

private lemma chainAll_iff_chainTrunc.{u, v} {PropVar : Type u} {Ag : Type v}
    (k : ℕ) (p₀ : PropVar) (φ : Formula PropVar Ag) (hφ : φ.inLanguage langELDF = true) :
    ∀ (d : ℕ) (i : Fin (k + 2)), φ.modalDepth ≤ d → i.val + d ≤ k →
      ((chainAll.{u, v} (Ag := Ag) k p₀).Satisfies i φ ↔
        (chainTrunc.{u, v} (Ag := Ag) k p₀).Satisfies i φ) := by
  induction φ with
  | var p => intro d i _ hi; simp [chainAll, chainTrunc, show i.val ≤ k by omega]
  | neg ψ ih =>
    intro d i hd hi; simp only [SimilarityModel.satisfies_neg]; exact not_congr (ih hφ d i hd hi)
  | imp ψ χ ihψ ihχ =>
    intro d i hd hi
    simp only [Formula.inLanguage_imp, Bool.and_eq_true] at hφ
    simp only [Formula.modalDepth_imp, Nat.max_le] at hd; simp only [SimilarityModel.satisfies_imp]
    exact imp_congr (ihψ hφ.1 d i hd.1 hi) (ihχ hφ.2 d i hd.2 hi)
  | know a ψ ih =>
    intro d i hd hi
    simp only [Formula.modalDepth_know] at hd; simp only [SimilarityModel.satisfies_know]
    refine forall_congr' fun j ↦ imp_congr_right fun hcap ↦ ?_
    exact ih hφ (d - 1) j (by omega) (by have := chainEdge_step k hcap; omega)
  | common _ _ => simp at hφ
  | dist G ψ ih =>
    intro d i hd hi
    simp only [Formula.inLanguage_dist, Bool.and_eq_true] at hφ
    simp only [Formula.modalDepth_dist] at hd; simp only [SimilarityModel.satisfies_dist]
    obtain ⟨b, hb⟩ := G.exists_mem
    refine forall_congr' fun j ↦ imp_congr_right fun hcap ↦ ?_
    have h0 : ({0} : Set (Fin 2)) ⊆ chainEdge k i j := fun x hx ↦
      hcap ((SimilarityModel.mem_distCap_iff (chainAll k p₀) G x).mpr ⟨b, hb, hx⟩)
    exact ih hφ.2 (d - 1) j (by omega) (by have := chainEdge_step k h0; omega)
  | field G ψ ih =>
    intro d i hd hi
    simp only [Formula.inLanguage_field, Bool.and_eq_true] at hφ
    simp only [Formula.modalDepth_field] at hd; simp only [SimilarityModel.satisfies_field]
    refine forall_congr' fun j ↦ imp_congr_right fun hcap ↦ ?_
    have h0 : ({0} : Set (Fin 2)) ⊆ chainEdge k i j := fun x hx ↦
      hcap ((SimilarityModel.mem_fieldCap_iff (chainAll k p₀) G x).mpr fun _ _ ↦ hx)
    exact ih hφ.2 (d - 1) j (by omega) (by have := chainEdge_step k h0; omega)

/-- `ELC` is not reducible to `ELDF` whenever `PropVar` and `Ag` are nonempty. -/
theorem not_isAtLeastAsExpressiveAs_langELC_langELDF.{u, v, w, w'}
    (PropVar : Type u) (Ag : Type v) [Nonempty PropVar] [Nonempty Ag] :
    ¬ IsAtLeastAsExpressiveAs.{u, v, w, w'} PropVar Ag langELC langELDF := by
  intro hexp
  obtain ⟨p₀⟩ := ‹Nonempty PropVar›; obtain ⟨a₀⟩ := ‹Nonempty Ag›
  let φ : LFormula langELC PropVar Ag := ⟨.common (Group.singleton a₀) (.var p₀), by simp⟩
  rcases hexp φ with ⟨ψ, hψ⟩
  let k := ψ.1.modalDepth
  let Mall := (chainAll.{u, v} (Ag := Ag) k p₀).ulift.{w, w'}
  let Mtrunc := (chainTrunc.{u, v} (Ag := Ag) k p₀).ulift.{w, w'}
  let s₀ : Fin (k + 2) := ⟨0, Nat.zero_lt_succ _⟩
  have hall : (chainAll.{u, v} (Ag := Ag) k p₀).Satisfies s₀ φ.1 := by
    rw [SimilarityModel.satisfies_common_iff_transGen]; intro t _; simp [chainAll]
  have h1 : Mall.Satisfies (ULift.up s₀) ψ.1 :=
    (hψ Mall (ULift.up s₀)).mp ((SimilarityModel.satisfies_ulift_iff _ _ _).mpr hall)
  have h2 : Mtrunc.Satisfies (ULift.up s₀) ψ.1 :=
    (SimilarityModel.satisfies_ulift_iff _ _ _).mpr
      ((chainAll_iff_chainTrunc k p₀ ψ.1 ψ.2 k s₀ le_rfl (by simp [s₀])).mp
        ((SimilarityModel.satisfies_ulift_iff _ _ _).mp h1))
  have h3 : (chainTrunc.{u, v} (Ag := Ag) k p₀).Satisfies s₀ φ.1 :=
    (SimilarityModel.satisfies_ulift_iff _ _ _).mp ((hψ Mtrunc (ULift.up s₀)).mpr h2)
  rw [SimilarityModel.satisfies_common_iff_transGen] at h3
  have hsat := h3 ⟨k + 1, by omega⟩ (chainTrunc_transGen_zero k p₀ a₀ k le_rfl)
  simp only [chainTrunc, SimilarityModel.satisfies_var] at hsat
  split_ifs at hsat with hle
  · omega
  · exact hsat

/-- **Lemma A.1, Clause 3**: when `|Ag| = 1` (and `PropVar` is nonempty),
`ELDF ≺ ELC`, and every language without common knowledge is strictly less expressive than
every language with common knowledge. -/
theorem lemma_exp1_part3.{u, v, w, w'} (PropVar : Type u) (Ag : Type v)
    [Nonempty PropVar] [Nonempty Ag] [Subsingleton Ag] :
    IsStrictlyLessExpressive.{u, v, w, w'} PropVar Ag langELDF langELC ∧
      (∀ L₁ L₂ : Language, L₁.hasC = false → L₂.hasC = true →
        IsStrictlyLessExpressive.{u, v, w, w'} PropVar Ag L₁ L₂) := by
  have hDF_C : IsStrictlyLessExpressive.{u, v, w, w'} PropVar Ag langELDF langELC :=
    ⟨isAtLeastAsExpressiveAs_trans (isEquallyExpressive_dropDF.{u, v, w, w'} langELDF).1
        (isAtLeastAsExpressiveAs_of_le (by simp [dropDF])),
      not_isAtLeastAsExpressiveAs_langELC_langELDF.{u, v, w, w'} PropVar Ag⟩
  refine ⟨hDF_C, fun L₁ L₂ hL₁ hL₂ ↦ ?_⟩
  have h₁ : L₁ ≤ langELDF := by simp [Language.le_iff, hL₁]
  have h₂ : langELC ≤ L₂ := by simp [Language.le_iff, hL₂]
  exact ⟨isAtLeastAsExpressiveAs_trans (isAtLeastAsExpressiveAs_of_le h₁)
      (isAtLeastAsExpressiveAs_trans hDF_C.1 (isAtLeastAsExpressiveAs_of_le h₂)),
    not_isAtLeastAsExpressiveAs_of_le_of_le h₂ h₁
      (not_isAtLeastAsExpressiveAs_langELC_langELDF.{u, v, w, w'} PropVar Ag)⟩

/-- **Lemma A.1**: complete expressivity characterization when
`Fintype.card Ag = 1` (and `PropVar` is nonempty). -/
theorem lemma_exp1.{u, v, w, w'} (PropVar : Type u) (Ag : Type v)
    [Nonempty PropVar] [Fintype Ag] (hcard : Fintype.card Ag = 1) :
    (IsEquallyExpressive.{u, v, w, w'} PropVar Ag langEL langELD ∧
        IsEquallyExpressive.{u, v, w, w'} PropVar Ag langEL langELF ∧
        IsEquallyExpressive.{u, v, w, w'} PropVar Ag langEL langELDF) ∧
      (IsEquallyExpressive.{u, v, w, w'} PropVar Ag langELC langELCD ∧
        IsEquallyExpressive.{u, v, w, w'} PropVar Ag langELC langELCF ∧
        IsEquallyExpressive.{u, v, w, w'} PropVar Ag langELC langELCDF) ∧
      IsStrictlyLessExpressive.{u, v, w, w'} PropVar Ag langELDF langELC := by
  obtain ⟨hne, huniq⟩ := Fintype.card_eq_one_iff_nonempty_unique.mp hcard
  have : Subsingleton Ag := ⟨fun a b ↦ (huniq a).trans (huniq b).symm⟩
  have p1 := lemma_exp1_part1.{u, v, w, w'} PropVar Ag
  have p2 := lemma_exp1_part2.{u, v, w, w'} PropVar Ag
  have p3 := lemma_exp1_part3.{u, v, w, w'} PropVar Ag
  exact ⟨⟨p1.1, p1.2.1, p1.2.2.1⟩, ⟨p2.1, p2.2.1, p2.2.2.1⟩, p3.1⟩

/-! ### Lemma A.2: Non-Reducibility Separations When `|Ag| ≥ 2` -/

private abbrev pointModel.{u, v} {PropVar : Type u} {Ag : Type v} [DecidableEq Ag]
    (p₀ : PropVar) (a b : Ag) : SimilarityModel.{u, v, 0, 0} PropVar Ag where
  World := Unit
  world_nonempty := ⟨()⟩
  Ability := Fin 3
  edge _ _ := Set.univ
  cap c := if c = a then {0, 1} else if c = b then {0, 2} else ∅
  val _ := {p₀}
  positivity _ _ _ := rfl
  symm _ _ := rfl

private def cycle4Edge (i j : Fin 4) : Set (Fin 3) :=
  if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) ∨ (i = 2 ∧ j = 3) ∨ (i = 3 ∧ j = 2) then {0, 2}
  else if (i = 0 ∧ j = 3) ∨ (i = 3 ∧ j = 0) ∨ (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1) then {0, 1}
  else ∅

private abbrev cycle4Model.{u, v} {PropVar : Type u} {Ag : Type v} [DecidableEq Ag]
    (p₀ : PropVar) (a b : Ag) : SimilarityModel.{u, v, 0, 0} PropVar Ag where
  World := Fin 4
  world_nonempty := ⟨0⟩
  Ability := Fin 3
  edge := cycle4Edge
  cap c := if c = a then {0, 1} else if c = b then {0, 2} else ∅
  val _ := {p₀}
  positivity i j h := by
    by_contra hij
    have h1 : (1 : Fin 3) ∈ cycle4Edge i j := h.symm ▸ trivial
    have h2 : (2 : Fin 3) ∈ cycle4Edge i j := h.symm ▸ trivial
    fin_cases i <;> fin_cases j <;> simp [cycle4Edge] at hij h1 h2
  symm i j := by fin_cases i <;> fin_cases j <;> simp [cycle4Edge]

private lemma cycle4_exists_sub {S : Set (Fin 3)}
    (hS : S ⊆ {0, 1} ∨ S ⊆ {0, 2}) (u : Fin 4) : ∃ t : Fin 4, S ⊆ cycle4Edge u t := by
  rcases hS with h1 | h2
  · fin_cases u
    · exact ⟨3, h1.trans (by simp [cycle4Edge])⟩
    · exact ⟨2, h1.trans (by simp [cycle4Edge])⟩
    · exact ⟨1, h1.trans (by simp [cycle4Edge])⟩
    · exact ⟨0, h1.trans (by simp [cycle4Edge])⟩
  · fin_cases u
    · exact ⟨1, h2.trans (by simp [cycle4Edge])⟩
    · exact ⟨0, h2.trans (by simp [cycle4Edge])⟩
    · exact ⟨3, h2.trans (by simp [cycle4Edge])⟩
    · exact ⟨2, h2.trans (by simp [cycle4Edge])⟩

private lemma cycle4_cap_sub.{u, v} {PropVar : Type u} {Ag : Type v} [DecidableEq Ag]
    (p₀ : PropVar) (a b c : Ag) :
    (cycle4Model.{u, v} p₀ a b).cap c ⊆ {0, 1} ∨ (cycle4Model.{u, v} p₀ a b).cap c ⊆ {0, 2} := by
  dsimp [cycle4Model]; split_ifs
  · exact Or.inl Set.Subset.rfl
  · exact Or.inr Set.Subset.rfl
  · exact Or.inl (Set.empty_subset _)

private lemma cycle4_iff_point.{u, v} {PropVar : Type u} {Ag : Type v} [DecidableEq Ag]
    (p₀ : PropVar) (a b : Ag) :
    ∀ (m : ℕ) (φ : Formula PropVar Ag),
      φ.commonDepth ≤ m → φ.inLanguage langELCF = true → ∀ u : Fin 4,
        ((cycle4Model.{u, v} p₀ a b).Satisfies u φ ↔
          (pointModel.{u, v} p₀ a b).Satisfies () φ) := by
  intro m; induction m using Nat.strongRecOn with
  | ind m ihm =>
    intro φ hm hφ; induction φ with
    | var p => intro u; simp [cycle4Model, pointModel]
    | neg ψ ih => intro u; simp only [SimilarityModel.satisfies_neg]; exact not_congr (ih hm hφ u)
    | imp ψ χ ihψ ihχ =>
      intro u; simp only [Formula.inLanguage_imp, Bool.and_eq_true] at hφ
      simp only [Formula.commonDepth_imp, Nat.max_le] at hm
      simp only [SimilarityModel.satisfies_imp]
      exact imp_congr (ihψ hm.1 hφ.1 u) (ihχ hm.2 hφ.2 u)
    | know c ψ ih =>
      intro u; simp only [SimilarityModel.satisfies_know]
      refine ⟨fun h _ _ ↦ ?_, fun h t _ ↦ (ih hm hφ t).mpr (h () (Set.subset_univ _))⟩
      obtain ⟨t, ht⟩ := cycle4_exists_sub (cycle4_cap_sub p₀ a b c) u
      exact (ih hm hφ t).mp (h t ht)
    | common G ψ _ =>
      intro u; simp only [Formula.inLanguage_common, Bool.and_eq_true] at hφ
      simp only [Formula.commonDepth_common] at hm; simp only [SimilarityModel.satisfies_common]
      refine forall_congr' fun n ↦ imp_congr_right fun _ ↦ ?_
      exact ihm ψ.commonDepth (by omega) (Formula.iterEveryone G n ψ) (by simp) (by simp [hφ.2]) u
    | dist _ _ => simp at hφ
    | field G ψ ih =>
      intro u; simp only [Formula.inLanguage_field, Bool.and_eq_true] at hφ
      simp only [SimilarityModel.satisfies_field]
      obtain ⟨c, hc⟩ := G.exists_mem
      have hsub : (cycle4Model.{u, v} p₀ a b).fieldCap G ⊆ {0, 1} ∨
          (cycle4Model.{u, v} p₀ a b).fieldCap G ⊆ {0, 2} :=
        (cycle4_cap_sub p₀ a b c).imp
          (fun h x hx ↦ h ((SimilarityModel.mem_fieldCap_iff _ G x).mp hx c hc))
          (fun h x hx ↦ h ((SimilarityModel.mem_fieldCap_iff _ G x).mp hx c hc))
      refine ⟨fun h _ _ ↦ ?_, fun h t _ ↦ (ih hm hφ.2 t).mpr (h () (Set.subset_univ _))⟩
      obtain ⟨t, ht⟩ := cycle4_exists_sub hsub u
      exact (ih hm hφ.2 t).mp (h t ht)

private abbrev twoStateModel.{u, v} {PropVar : Type u} {Ag : Type v} [DecidableEq Ag]
    (p₀ : PropVar) (a b : Ag) : SimilarityModel.{u, v, 0, 0} PropVar Ag where
  World := Bool
  world_nonempty := ⟨true⟩
  Ability := Fin 3
  edge s t := if s = t then Set.univ else {0}
  cap c := if c = a then {0, 1} else if c = b then {0, 2} else {0, 1}
  val s := if s then {p₀} else ∅
  positivity s t h := by
    by_contra hst; simp only [hst, ↓reduceIte] at h
    have h1 : (1 : Fin 3) ∈ ({0} : Set (Fin 3)) := h.symm ▸ trivial; simp at h1
  symm _ _ := by simp [eq_comm]

private lemma twoState_eq_true_of_sub.{u, v} {PropVar : Type u} {Ag : Type v} [DecidableEq Ag]
    (p₀ : PropVar) (a b : Ag) {S : Set (Fin 3)}
    (hS : ({0, 1} : Set (Fin 3)) ⊆ S ∨ ({0, 2} : Set (Fin 3)) ⊆ S) {t : Bool}
    (h : S ⊆ (twoStateModel.{u, v} p₀ a b).edge true t) : t = true := by
  cases t
  · rcases hS with h1 | h2
    · have hm : (1 : Fin 3) ∈ ({0} : Set (Fin 3)) := h (h1 (by simp)); simp at hm
    · have hm : (2 : Fin 3) ∈ ({0} : Set (Fin 3)) := h (h2 (by simp)); simp at hm
  · rfl

private lemma twoState_iff_point.{u, v} {PropVar : Type u} {Ag : Type v} [DecidableEq Ag]
    (p₀ : PropVar) (a b : Ag) :
    ∀ (m : ℕ) (φ : Formula PropVar Ag),
      φ.commonDepth ≤ m → φ.inLanguage langELCD = true →
        ((twoStateModel.{u, v} p₀ a b).Satisfies true φ ↔
          (pointModel.{u, v} p₀ a b).Satisfies () φ) := by
  intro m; induction m using Nat.strongRecOn with
  | ind m ihm =>
    intro φ hm hφ; induction φ with
    | var p => simp [twoStateModel, pointModel]
    | neg ψ ih => simp only [SimilarityModel.satisfies_neg]; exact not_congr (ih hm hφ)
    | imp ψ χ ihψ ihχ =>
      simp only [Formula.inLanguage_imp, Bool.and_eq_true] at hφ
      simp only [Formula.commonDepth_imp, Nat.max_le] at hm
      simp only [SimilarityModel.satisfies_imp]
      exact imp_congr (ihψ hm.1 hφ.1) (ihχ hm.2 hφ.2)
    | know c ψ ih =>
      simp only [SimilarityModel.satisfies_know]
      have hcap : ({0, 1} : Set (Fin 3)) ⊆ (twoStateModel.{u, v} p₀ a b).cap c ∨
          ({0, 2} : Set (Fin 3)) ⊆ (twoStateModel.{u, v} p₀ a b).cap c := by
        dsimp [twoStateModel]; split_ifs
        · exact Or.inl Set.Subset.rfl
        · exact Or.inr Set.Subset.rfl
        · exact Or.inl Set.Subset.rfl
      refine ⟨fun h _ _ ↦ (ih hm hφ).mp (h true (by simp)), fun h t ht ↦ ?_⟩
      cases twoState_eq_true_of_sub p₀ a b hcap ht
      exact (ih hm hφ).mpr (h () (Set.subset_univ _))
    | common G ψ _ =>
      simp only [Formula.inLanguage_common, Bool.and_eq_true] at hφ
      simp only [Formula.commonDepth_common] at hm; simp only [SimilarityModel.satisfies_common]
      refine forall_congr' fun n ↦ imp_congr_right fun _ ↦ ?_
      exact ihm ψ.commonDepth (by omega) (Formula.iterEveryone G n ψ) (by simp) (by simp [hφ.2])
    | dist G ψ ih =>
      simp only [Formula.inLanguage_dist, Bool.and_eq_true] at hφ
      simp only [SimilarityModel.satisfies_dist]
      obtain ⟨c, hc⟩ := G.exists_mem
      have hcap : ({0, 1} : Set (Fin 3)) ⊆ (twoStateModel.{u, v} p₀ a b).distCap G ∨
          ({0, 2} : Set (Fin 3)) ⊆ (twoStateModel.{u, v} p₀ a b).distCap G := by
        have hsub : (twoStateModel.{u, v} p₀ a b).cap c ⊆ (twoStateModel.{u, v} p₀ a b).distCap G :=
          fun x hx ↦ (SimilarityModel.mem_distCap_iff _ G x).mpr ⟨c, hc, hx⟩
        dsimp [twoStateModel] at hsub; split_ifs at hsub
        · exact Or.inl hsub
        · exact Or.inr hsub
        · exact Or.inl hsub
      refine ⟨fun h _ _ ↦ (ih hm hφ.2).mp (h true (by simp)), fun h t ht ↦ ?_⟩
      cases twoState_eq_true_of_sub p₀ a b hcap ht
      exact (ih hm hφ.2).mpr (h () (Set.subset_univ _))
    | field _ _ => simp at hφ

/-- **Lemma A.2, Clause 1**: when `|Ag| ≥ 2` (and `PropVar` is nonempty),
no superlanguage `L` of `ELC` is reducible to any sublanguage `L'` of `ELDF`. -/
theorem lemma_exp2_part1.{u, v, w, w'} (PropVar : Type u) (Ag : Type v)
    [Nonempty PropVar] (hag : ∃ a b : Ag, a ≠ b) :
    ∀ L L' : Language, langELC ≤ L → L' ≤ langELDF →
      ¬ IsAtLeastAsExpressiveAs.{u, v, w, w'} PropVar Ag L L' := by
  obtain ⟨a, _, _⟩ := hag; have : Nonempty Ag := ⟨a⟩
  exact fun _ _ hL hL' ↦ not_isAtLeastAsExpressiveAs_of_le_of_le hL hL'
    (not_isAtLeastAsExpressiveAs_langELC_langELDF.{u, v, w, w'} PropVar Ag)

/-- **Lemma A.2, Clause 2**: when `|Ag| ≥ 2` (and `PropVar` is nonempty),
no superlanguage `L` of `ELD` is reducible to any sublanguage `L'` of `ELCF`. -/
theorem lemma_exp2_part2.{u, v, w, w'} (PropVar : Type u) (Ag : Type v)
    [Nonempty PropVar] (hag : ∃ a b : Ag, a ≠ b) :
    ∀ L L' : Language, langELD ≤ L → L' ≤ langELCF →
      ¬ IsAtLeastAsExpressiveAs.{u, v, w, w'} PropVar Ag L L' := by
  classical
  intro L L' hL hL'
  refine not_isAtLeastAsExpressiveAs_of_le_of_le hL hL' fun hexp ↦ ?_
  obtain ⟨p₀⟩ := ‹Nonempty PropVar›; obtain ⟨a, b, hab⟩ := hag
  let φ : LFormula langELD PropVar Ag := ⟨.dist (Group.pair a b) (.botOf p₀), by simp⟩
  rcases hexp φ with ⟨ψ, hψ⟩
  let M4 := (cycle4Model.{u, v} p₀ a b).ulift.{w, w'}
  let M1 := (pointModel.{u, v} p₀ a b).ulift.{w, w'}
  have hsat4 : (cycle4Model.{u, v} p₀ a b).Satisfies 0 φ.1 := by
    rw [SimilarityModel.satisfies_dist]; intro t ht
    have ha1 : (1 : Fin 3) ∈ (cycle4Model.{u, v} p₀ a b).distCap (Group.pair a b) :=
      (SimilarityModel.mem_distCap_iff _ _ _).mpr
        ⟨a, Group.mem_pair_iff.mpr (Or.inl rfl), by simp [cycle4Model]⟩
    have hb2 : (2 : Fin 3) ∈ (cycle4Model.{u, v} p₀ a b).distCap (Group.pair a b) :=
      (SimilarityModel.mem_distCap_iff _ _ _).mpr
        ⟨b, Group.mem_pair_iff.mpr (Or.inr rfl), by simp [cycle4Model, hab.symm]⟩
    have h1 := ht ha1; have h2 := ht hb2; fin_cases t <;> simp_all [cycle4Model, cycle4Edge]
  have h1 : M4.Satisfies (ULift.up (0 : Fin 4)) ψ.1 :=
    (hψ M4 (ULift.up 0)).mp ((SimilarityModel.satisfies_ulift_iff _ _ _).mpr hsat4)
  have h2 : M1.Satisfies (ULift.up ()) ψ.1 :=
    (SimilarityModel.satisfies_ulift_iff _ _ _).mpr
      ((cycle4_iff_point p₀ a b ψ.1.commonDepth ψ.1 le_rfl ψ.2 0).mp
        ((SimilarityModel.satisfies_ulift_iff _ _ _).mp h1))
  have h3 : (pointModel.{u, v} p₀ a b).Satisfies () φ.1 :=
    (SimilarityModel.satisfies_ulift_iff _ _ _).mp ((hψ M1 (ULift.up ())).mpr h2)
  rw [SimilarityModel.satisfies_dist] at h3
  exact (pointModel p₀ a b).satisfies_botOf () p₀ (h3 () (Set.subset_univ _))

/-- **Lemma A.2, Clause 3**: when `|Ag| ≥ 2` (and `PropVar` is nonempty),
no superlanguage `L` of `ELF` is reducible to any sublanguage `L'` of `ELCD`. -/
theorem lemma_exp2_part3.{u, v, w, w'} (PropVar : Type u) (Ag : Type v)
    [Nonempty PropVar] (hag : ∃ a b : Ag, a ≠ b) :
    ∀ L L' : Language, langELF ≤ L → L' ≤ langELCD →
      ¬ IsAtLeastAsExpressiveAs.{u, v, w, w'} PropVar Ag L L' := by
  classical
  intro L L' hL hL'
  refine not_isAtLeastAsExpressiveAs_of_le_of_le hL hL' fun hexp ↦ ?_
  obtain ⟨p₀⟩ := ‹Nonempty PropVar›; obtain ⟨a, b, hab⟩ := hag
  let φ : LFormula langELF PropVar Ag := ⟨.field (Group.pair a b) (.var p₀), by simp⟩
  rcases hexp φ with ⟨ψ, hψ⟩
  let M2 := (twoStateModel.{u, v} p₀ a b).ulift.{w, w'}
  let M1 := (pointModel.{u, v} p₀ a b).ulift.{w, w'}
  have hsat1 : (pointModel.{u, v} p₀ a b).Satisfies () φ.1 := by
    rw [SimilarityModel.satisfies_field]; intro _ _; simp [pointModel]
  have h1 : M1.Satisfies (ULift.up ()) ψ.1 :=
    (hψ M1 (ULift.up ())).mp ((SimilarityModel.satisfies_ulift_iff _ _ _).mpr hsat1)
  have h2 : M2.Satisfies (ULift.up true) ψ.1 :=
    (SimilarityModel.satisfies_ulift_iff _ _ _).mpr
      ((twoState_iff_point p₀ a b ψ.1.commonDepth ψ.1 le_rfl ψ.2).mpr
        ((SimilarityModel.satisfies_ulift_iff _ _ _).mp h1))
  have h3 : (twoStateModel.{u, v} p₀ a b).Satisfies true φ.1 :=
    (SimilarityModel.satisfies_ulift_iff _ _ _).mp ((hψ M2 (ULift.up true)).mpr h2)
  rw [SimilarityModel.satisfies_field] at h3
  have hsub : (twoStateModel.{u, v} p₀ a b).fieldCap (Group.pair a b) ⊆
      (twoStateModel.{u, v} p₀ a b).edge true false := by
    intro x hx
    have hxa : x ∈ (twoStateModel.{u, v} p₀ a b).cap a :=
      (SimilarityModel.mem_fieldCap_iff _ _ x).mp hx a (Group.mem_pair_iff.mpr (Or.inl rfl))
    have hxb : x ∈ (twoStateModel.{u, v} p₀ a b).cap b :=
      (SimilarityModel.mem_fieldCap_iff _ _ x).mp hx b (Group.mem_pair_iff.mpr (Or.inr rfl))
    fin_cases x <;> simp_all [twoStateModel, hab.symm]
  have hfalse := h3 false hsub; simp [twoStateModel] at hfalse

/-- **Lemma A.2**: complete non-reducibility characterization when
`2 ≤ Fintype.card Ag` (and `PropVar` is nonempty). -/
theorem lemma_exp2.{u, v, w, w'} (PropVar : Type u) (Ag : Type v)
    [Nonempty PropVar] [Fintype Ag] (hcard : 2 ≤ Fintype.card Ag) :
    (∀ L L' : Language, langELC ≤ L → L' ≤ langELDF →
        ¬ IsAtLeastAsExpressiveAs.{u, v, w, w'} PropVar Ag L L') ∧
      (∀ L L' : Language, langELD ≤ L → L' ≤ langELCF →
        ¬ IsAtLeastAsExpressiveAs.{u, v, w, w'} PropVar Ag L L') ∧
      (∀ L L' : Language, langELF ≤ L → L' ≤ langELCD →
        ¬ IsAtLeastAsExpressiveAs.{u, v, w, w'} PropVar Ag L L') := by
  have hag : ∃ a b : Ag, a ≠ b := Fintype.one_lt_card_iff.mp (by omega)
  exact ⟨lemma_exp2_part1.{u, v, w, w'} PropVar Ag hag,
    lemma_exp2_part2.{u, v, w, w'} PropVar Ag hag,
    lemma_exp2_part3.{u, v, w, w'} PropVar Ag hag⟩

/-! ### Corollary A.3: Complete Expressivity Hierarchy When `|Ag| ≥ 2` -/

/-- **Corollary A.3, Clause 1 (`main.tex` line 803)**: `EL ≺ ELC`, `ELD ≺ ELCD`, `ELF ≺ ELCF`,
and `ELDF ≺ ELCDF`. -/
theorem corollary_exp_part1.{u, v, w, w'} (PropVar : Type u) (Ag : Type v)
    [Nonempty PropVar] (hag : ∃ a b : Ag, a ≠ b) :
    IsStrictlyLessExpressive.{u, v, w, w'} PropVar Ag langEL langELC ∧
      IsStrictlyLessExpressive.{u, v, w, w'} PropVar Ag langELD langELCD ∧
      IsStrictlyLessExpressive.{u, v, w, w'} PropVar Ag langELF langELCF ∧
      IsStrictlyLessExpressive.{u, v, w, w'} PropVar Ag langELDF langELCDF := by
  have h1 := lemma_exp2_part1.{u, v, w, w'} PropVar Ag hag
  exact ⟨isStrictlyLessExpressive_of_le_of_not (by simp) (h1 langELC langEL (by simp) (by simp)),
    isStrictlyLessExpressive_of_le_of_not (by simp) (h1 langELCD langELD (by simp) (by simp)),
    isStrictlyLessExpressive_of_le_of_not (by simp) (h1 langELCF langELF (by simp) (by simp)),
    isStrictlyLessExpressive_of_le_of_not (by simp) (h1 langELCDF langELDF (by simp) (by simp))⟩

/-- **Corollary A.3, Clause 2 (`main.tex` line 804)**: `EL ≺ ELD`, `ELC ≺ ELCD`, `ELF ≺ ELDF`,
and `ELCF ≺ ELCDF`. -/
theorem corollary_exp_part2.{u, v, w, w'} (PropVar : Type u) (Ag : Type v)
    [Nonempty PropVar] (hag : ∃ a b : Ag, a ≠ b) :
    IsStrictlyLessExpressive.{u, v, w, w'} PropVar Ag langEL langELD ∧
      IsStrictlyLessExpressive.{u, v, w, w'} PropVar Ag langELC langELCD ∧
      IsStrictlyLessExpressive.{u, v, w, w'} PropVar Ag langELF langELDF ∧
      IsStrictlyLessExpressive.{u, v, w, w'} PropVar Ag langELCF langELCDF := by
  have h2 := lemma_exp2_part2.{u, v, w, w'} PropVar Ag hag
  exact ⟨isStrictlyLessExpressive_of_le_of_not (by simp) (h2 langELD langEL (by simp) (by simp)),
    isStrictlyLessExpressive_of_le_of_not (by simp) (h2 langELCD langELC (by simp) (by simp)),
    isStrictlyLessExpressive_of_le_of_not (by simp) (h2 langELDF langELF (by simp) (by simp)),
    isStrictlyLessExpressive_of_le_of_not (by simp) (h2 langELCDF langELCF (by simp) (by simp))⟩

/-- **Corollary A.3, Clause 3 (`main.tex` line 805)**: `EL ≺ ELF`, `ELC ≺ ELCF`, `ELD ≺ ELDF`,
and `ELCD ≺ ELCDF`. -/
theorem corollary_exp_part3.{u, v, w, w'} (PropVar : Type u) (Ag : Type v)
    [Nonempty PropVar] (hag : ∃ a b : Ag, a ≠ b) :
    IsStrictlyLessExpressive.{u, v, w, w'} PropVar Ag langEL langELF ∧
      IsStrictlyLessExpressive.{u, v, w, w'} PropVar Ag langELC langELCF ∧
      IsStrictlyLessExpressive.{u, v, w, w'} PropVar Ag langELD langELDF ∧
      IsStrictlyLessExpressive.{u, v, w, w'} PropVar Ag langELCD langELCDF := by
  have h3 := lemma_exp2_part3.{u, v, w, w'} PropVar Ag hag
  exact ⟨isStrictlyLessExpressive_of_le_of_not (by simp) (h3 langELF langEL (by simp) (by simp)),
    isStrictlyLessExpressive_of_le_of_not (by simp) (h3 langELCF langELC (by simp) (by simp)),
    isStrictlyLessExpressive_of_le_of_not (by simp) (h3 langELDF langELD (by simp) (by simp)),
    isStrictlyLessExpressive_of_le_of_not (by simp) (h3 langELCDF langELCD (by simp) (by simp))⟩

/-- **Corollary A.3, Clause 4 (`main.tex` line 806)**: `ELC`, `ELD`, and `ELF` are pairwise
expressively incomparable. -/
theorem corollary_exp_part4.{u, v, w, w'} (PropVar : Type u) (Ag : Type v)
    [Nonempty PropVar] (hag : ∃ a b : Ag, a ≠ b) :
    IsExpressivelyIncomparable.{u, v, w, w'} PropVar Ag langELC langELD ∧
      IsExpressivelyIncomparable.{u, v, w, w'} PropVar Ag langELC langELF ∧
      IsExpressivelyIncomparable.{u, v, w, w'} PropVar Ag langELD langELF := by
  have h1 := lemma_exp2_part1.{u, v, w, w'} PropVar Ag hag
  have h2 := lemma_exp2_part2.{u, v, w, w'} PropVar Ag hag
  have h3 := lemma_exp2_part3.{u, v, w, w'} PropVar Ag hag
  exact ⟨⟨h1 langELC langELD (by simp) (by simp), h2 langELD langELC (by simp) (by simp)⟩,
    ⟨h1 langELC langELF (by simp) (by simp), h3 langELF langELC (by simp) (by simp)⟩,
    ⟨h2 langELD langELF (by simp) (by simp), h3 langELF langELD (by simp) (by simp)⟩⟩

/-- **Corollary A.3, Clause 5 (`main.tex` line 807)**: `ELCD`, `ELCF`, and `ELDF` are pairwise
expressively incomparable. -/
theorem corollary_exp_part5.{u, v, w, w'} (PropVar : Type u) (Ag : Type v)
    [Nonempty PropVar] (hag : ∃ a b : Ag, a ≠ b) :
    IsExpressivelyIncomparable.{u, v, w, w'} PropVar Ag langELCD langELCF ∧
      IsExpressivelyIncomparable.{u, v, w, w'} PropVar Ag langELCD langELDF ∧
      IsExpressivelyIncomparable.{u, v, w, w'} PropVar Ag langELCF langELDF := by
  have h1 := lemma_exp2_part1.{u, v, w, w'} PropVar Ag hag
  have h2 := lemma_exp2_part2.{u, v, w, w'} PropVar Ag hag
  have h3 := lemma_exp2_part3.{u, v, w, w'} PropVar Ag hag
  exact ⟨⟨h2 langELCD langELCF (by simp) (by simp), h3 langELCF langELCD (by simp) (by simp)⟩,
    ⟨h1 langELCD langELDF (by simp) (by simp), h3 langELDF langELCD (by simp) (by simp)⟩,
    ⟨h1 langELCF langELDF (by simp) (by simp), h2 langELDF langELCF (by simp) (by simp)⟩⟩

/-- **Corollary A.3, Clause 6 (`main.tex` line 808)**: `ELC` is expressively incomparable with
`ELDF`. -/
theorem corollary_exp_part6.{u, v, w, w'} (PropVar : Type u) (Ag : Type v)
    [Nonempty PropVar] (hag : ∃ a b : Ag, a ≠ b) :
    IsExpressivelyIncomparable.{u, v, w, w'} PropVar Ag langELC langELDF :=
  ⟨lemma_exp2_part1.{u, v, w, w'} PropVar Ag hag langELC langELDF (by simp) (by simp),
    lemma_exp2_part2.{u, v, w, w'} PropVar Ag hag langELDF langELC (by simp) (by simp)⟩

/-- **Corollary A.3, Clause 7 (`main.tex` line 809)**: `ELD` is expressively incomparable with
`ELCF`. -/
theorem corollary_exp_part7.{u, v, w, w'} (PropVar : Type u) (Ag : Type v)
    [Nonempty PropVar] (hag : ∃ a b : Ag, a ≠ b) :
    IsExpressivelyIncomparable.{u, v, w, w'} PropVar Ag langELD langELCF :=
  ⟨lemma_exp2_part2.{u, v, w, w'} PropVar Ag hag langELD langELCF (by simp) (by simp),
    lemma_exp2_part1.{u, v, w, w'} PropVar Ag hag langELCF langELD (by simp) (by simp)⟩

/-- **Corollary A.3, Clause 8 (`main.tex` line 810)**: `ELF` is expressively incomparable with
`ELCD`. -/
theorem corollary_exp_part8.{u, v, w, w'} (PropVar : Type u) (Ag : Type v)
    [Nonempty PropVar] (hag : ∃ a b : Ag, a ≠ b) :
    IsExpressivelyIncomparable.{u, v, w, w'} PropVar Ag langELF langELCD :=
  ⟨lemma_exp2_part3.{u, v, w, w'} PropVar Ag hag langELF langELCD (by simp) (by simp),
    lemma_exp2_part1.{u, v, w, w'} PropVar Ag hag langELCD langELF (by simp) (by simp)⟩

/-- **Corollary A.3 (`main.tex` lines 800--812)**: complete expressivity hierarchy of all eight
epistemic languages when `2 ≤ Fintype.card Ag` (and `PropVar` is nonempty). -/
theorem corollary_exp.{u, v, w, w'} (PropVar : Type u) (Ag : Type v)
    [Nonempty PropVar] [Fintype Ag] (hcard : 2 ≤ Fintype.card Ag) :
    (IsStrictlyLessExpressive.{u, v, w, w'} PropVar Ag langEL langELC ∧
        IsStrictlyLessExpressive.{u, v, w, w'} PropVar Ag langELD langELCD ∧
        IsStrictlyLessExpressive.{u, v, w, w'} PropVar Ag langELF langELCF ∧
        IsStrictlyLessExpressive.{u, v, w, w'} PropVar Ag langELDF langELCDF) ∧
      (IsStrictlyLessExpressive.{u, v, w, w'} PropVar Ag langEL langELD ∧
        IsStrictlyLessExpressive.{u, v, w, w'} PropVar Ag langELC langELCD ∧
        IsStrictlyLessExpressive.{u, v, w, w'} PropVar Ag langELF langELDF ∧
        IsStrictlyLessExpressive.{u, v, w, w'} PropVar Ag langELCF langELCDF) ∧
      (IsStrictlyLessExpressive.{u, v, w, w'} PropVar Ag langEL langELF ∧
        IsStrictlyLessExpressive.{u, v, w, w'} PropVar Ag langELC langELCF ∧
        IsStrictlyLessExpressive.{u, v, w, w'} PropVar Ag langELD langELDF ∧
        IsStrictlyLessExpressive.{u, v, w, w'} PropVar Ag langELCD langELCDF) ∧
      (IsExpressivelyIncomparable.{u, v, w, w'} PropVar Ag langELC langELD ∧
        IsExpressivelyIncomparable.{u, v, w, w'} PropVar Ag langELC langELF ∧
        IsExpressivelyIncomparable.{u, v, w, w'} PropVar Ag langELD langELF) ∧
      (IsExpressivelyIncomparable.{u, v, w, w'} PropVar Ag langELCD langELCF ∧
        IsExpressivelyIncomparable.{u, v, w, w'} PropVar Ag langELCD langELDF ∧
        IsExpressivelyIncomparable.{u, v, w, w'} PropVar Ag langELCF langELDF) ∧
      IsExpressivelyIncomparable.{u, v, w, w'} PropVar Ag langELC langELDF ∧
      IsExpressivelyIncomparable.{u, v, w, w'} PropVar Ag langELD langELCF ∧
      IsExpressivelyIncomparable.{u, v, w, w'} PropVar Ag langELF langELCD := by
  have hag : ∃ a b : Ag, a ≠ b := Fintype.one_lt_card_iff.mp (by omega)
  exact ⟨corollary_exp_part1.{u, v, w, w'} PropVar Ag hag,
    corollary_exp_part2.{u, v, w, w'} PropVar Ag hag,
    corollary_exp_part3.{u, v, w, w'} PropVar Ag hag,
    corollary_exp_part4.{u, v, w, w'} PropVar Ag hag,
    corollary_exp_part5.{u, v, w, w'} PropVar Ag hag,
    corollary_exp_part6.{u, v, w, w'} PropVar Ag hag,
    corollary_exp_part7.{u, v, w, w'} PropVar Ag hag,
    corollary_exp_part8.{u, v, w, w'} PropVar Ag hag⟩

end Papers.arxiv_2407_00687
