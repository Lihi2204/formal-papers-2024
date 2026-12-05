module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Antonio J. Calderón Martín and José M. Sánchez Delgado, "On the Structure of Graded Lie
Superalgebras", arXiv:2403.08494 (v1, 2024-03-13; DOI 10.1142/S0217732312501428),
https://arxiv.org/abs/2403.08494. Original paper copyright (c) 2012/2024 the authors, licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv-2403.08494/README.md. -/

public import Papers.arxiv_2403_08494.GrSimple
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.RingTheory.Finiteness.Lattice

/-!
# Small-Support Classification (`|Σ_G| ≤ 2`)

This module formalizes the small-support classification in Section 3 of Antonio J. Calderón Martín
and José M. Sánchez Delgado, *On the Structure of Graded Lie Superalgebras* (`arXiv:2403.08494v1`,
`main.tex`), establishing the four-way classification for connected
supports with `|Σ_G| ≤ 2` (`\label{cardinal2}`).

## Main declarations

- `Papers.arxiv_2403_08494.IsSmallSupportTypeTwo`,
  `Papers.arxiv_2403_08494.IsSmallSupportTypeThree`,
  `Papers.arxiv_2403_08494.IsSmallSupportTypeFour`,
  `Papers.arxiv_2403_08494.IsSmallSupportNonSimple`: the non-gr-simple small-support classes
  (2), (3), and (4) of `\label{cardinal2}`.
- `Papers.arxiv_2403_08494.isGrSimple_or_smallSupport_of_encard_le_two`: repaired
  small-support classification (`\label{cardinal2}`) under `Σ_G`-connectedness.

## Source correspondence

- `main.tex` (`arXiv:2403.08494v1`), Section 3 (lines 1314–1410):
  `\label{cardinal2}` (see `README.md#formalization-notes` for the `Σ_G`-connectedness
  clarification).
-/

@[expose] public section

namespace Papers.arxiv_2403_08494

open Superalgebra

/-! ### Non-gr-simple small-support classes (2)–(4) (`\label{cardinal2}`) -/

section SmallSupportPredicates

variable {K L G : Type*} [Field K] [AddCommGroup L] [Module K L]
variable [CommGroup G] [DecidableEq G]
variable (ℒ : ZMod 2 → Submodule K L) (𝔏 : G → Submodule K L)
variable [DirectSum.Decomposition ℒ] [LieSuperalgebra K ℒ] [DirectSum.Decomposition 𝔏]

/-- Class (2) of `\label{cardinal2}`: `|Σ_G| = 1`, `(L, ℒ, 𝔏)` is not gr-simple, and there exists
`g ∈ G \ {1}` with `g = g⁻¹`, `support 𝔏 = {g}`, `L = [𝔏 g, 𝔏 g] ⊕ 𝔏 g`, `dim(𝔏 g) = 2`,
`dim([𝔏 g, 𝔏 g]) = n ∈ {1, 2, 3}`, and `dim(L) = 2 + n`. -/
def IsSmallSupportTypeTwo : Prop :=
  (support 𝔏).encard = 1 ∧ ¬ IsGrSimple ℒ 𝔏 ∧ Module.Finite K L ∧
    ∃ g : G, g ≠ 1 ∧ g = g⁻¹ ∧ support 𝔏 = {g} ∧
      bracketSubmodule ℒ (𝔏 g) (𝔏 g) ⊔ 𝔏 g = ⊤ ∧
      Disjoint (bracketSubmodule ℒ (𝔏 g) (𝔏 g)) (𝔏 g) ∧
      Module.finrank K ↥(𝔏 g) = 2 ∧
      ∃ n : ℕ, n ∈ ({1, 2, 3} : Set ℕ) ∧
        Module.finrank K ↥(bracketSubmodule ℒ (𝔏 g) (𝔏 g)) = n ∧
        Module.finrank K L = 2 + n

theorem isSmallSupportTypeTwo_def :
    IsSmallSupportTypeTwo ℒ 𝔏 =
      ((support 𝔏).encard = 1 ∧ ¬ IsGrSimple ℒ 𝔏 ∧ Module.Finite K L ∧
        ∃ g : G, g ≠ 1 ∧ g = g⁻¹ ∧ support 𝔏 = {g} ∧
          bracketSubmodule ℒ (𝔏 g) (𝔏 g) ⊔ 𝔏 g = ⊤ ∧
          Disjoint (bracketSubmodule ℒ (𝔏 g) (𝔏 g)) (𝔏 g) ∧
          Module.finrank K ↥(𝔏 g) = 2 ∧
          ∃ n : ℕ, n ∈ ({1, 2, 3} : Set ℕ) ∧
            Module.finrank K ↥(bracketSubmodule ℒ (𝔏 g) (𝔏 g)) = n ∧
            Module.finrank K L = 2 + n) := rfl

/-- Class (3) of `\label{cardinal2}`: `|Σ_G| = 2`, `(L, ℒ, 𝔏)` is a `3`-dimensional non-gr-simple
Lie superalgebra decomposing as `L = I ⊕ 𝔏 g⁻¹` for some `g ∈ G \ {1}` with `g ≠ g⁻¹`, where
`I = [𝔏 g, 𝔏 g⁻¹] ⊕ 𝔏 g` is a `2`-dimensional graded ideal of `(L, ℒ, 𝔏)`. -/
def IsSmallSupportTypeThree : Prop :=
  (support 𝔏).encard = 2 ∧ ¬ IsGrSimple ℒ 𝔏 ∧ Module.Finite K L ∧ Module.finrank K L = 3 ∧
    ∃ g : G, g ≠ 1 ∧ g ≠ g⁻¹ ∧ support 𝔏 = {g, g⁻¹} ∧
      let I := bracketSubmodule ℒ (𝔏 g) (𝔏 g⁻¹) ⊔ 𝔏 g
      IsGradedIdeal ℒ 𝔏 I ∧
        Disjoint (bracketSubmodule ℒ (𝔏 g) (𝔏 g⁻¹)) (𝔏 g) ∧
        Module.finrank K ↥I = 2 ∧
        I ⊔ 𝔏 g⁻¹ = ⊤ ∧
        Disjoint I (𝔏 g⁻¹)

theorem isSmallSupportTypeThree_def :
    IsSmallSupportTypeThree ℒ 𝔏 =
      ((support 𝔏).encard = 2 ∧ ¬ IsGrSimple ℒ 𝔏 ∧ Module.Finite K L ∧ Module.finrank K L = 3 ∧
        ∃ g : G, g ≠ 1 ∧ g ≠ g⁻¹ ∧ support 𝔏 = {g, g⁻¹} ∧
          let I := bracketSubmodule ℒ (𝔏 g) (𝔏 g⁻¹) ⊔ 𝔏 g
          IsGradedIdeal ℒ 𝔏 I ∧
            Disjoint (bracketSubmodule ℒ (𝔏 g) (𝔏 g⁻¹)) (𝔏 g) ∧
            Module.finrank K ↥I = 2 ∧
            I ⊔ 𝔏 g⁻¹ = ⊤ ∧
            Disjoint I (𝔏 g⁻¹)) := rfl

/-- Class (4) of `\label{cardinal2}`: `|Σ_G| = 2`, `(L, ℒ, 𝔏)` is not gr-simple, and there exists
`g ∈ G \ {1}` with `g ≠ g⁻¹`, `support 𝔏 = {g, g⁻¹}`,
`L = [𝔏 g, 𝔏 g⁻¹] ⊕ 𝔏 g ⊕ 𝔏 g⁻¹`, `dim(𝔏 g) = dim(𝔏 g⁻¹) = 2`,
`dim([𝔏 g, 𝔏 g⁻¹]) = n ∈ {0, 1, 2, 3, 4}`, and `dim(L) = 4 + n`. -/
def IsSmallSupportTypeFour : Prop :=
  (support 𝔏).encard = 2 ∧ ¬ IsGrSimple ℒ 𝔏 ∧ Module.Finite K L ∧
    ∃ g : G, g ≠ 1 ∧ g ≠ g⁻¹ ∧ support 𝔏 = {g, g⁻¹} ∧
      bracketSubmodule ℒ (𝔏 g) (𝔏 g⁻¹) ⊔ 𝔏 g ⊔ 𝔏 g⁻¹ = ⊤ ∧
      Disjoint (bracketSubmodule ℒ (𝔏 g) (𝔏 g⁻¹)) (𝔏 g ⊔ 𝔏 g⁻¹) ∧
      Disjoint (𝔏 g) (𝔏 g⁻¹) ∧
      Module.finrank K ↥(𝔏 g) = 2 ∧
      Module.finrank K ↥(𝔏 g⁻¹) = 2 ∧
      ∃ n : ℕ, n ∈ ({0, 1, 2, 3, 4} : Set ℕ) ∧
        Module.finrank K ↥(bracketSubmodule ℒ (𝔏 g) (𝔏 g⁻¹)) = n ∧
        Module.finrank K L = 4 + n

theorem isSmallSupportTypeFour_def :
    IsSmallSupportTypeFour ℒ 𝔏 =
      ((support 𝔏).encard = 2 ∧ ¬ IsGrSimple ℒ 𝔏 ∧ Module.Finite K L ∧
        ∃ g : G, g ≠ 1 ∧ g ≠ g⁻¹ ∧ support 𝔏 = {g, g⁻¹} ∧
          bracketSubmodule ℒ (𝔏 g) (𝔏 g⁻¹) ⊔ 𝔏 g ⊔ 𝔏 g⁻¹ = ⊤ ∧
          Disjoint (bracketSubmodule ℒ (𝔏 g) (𝔏 g⁻¹)) (𝔏 g ⊔ 𝔏 g⁻¹) ∧
          Disjoint (𝔏 g) (𝔏 g⁻¹) ∧
          Module.finrank K ↥(𝔏 g) = 2 ∧
          Module.finrank K ↥(𝔏 g⁻¹) = 2 ∧
          ∃ n : ℕ, n ∈ ({0, 1, 2, 3, 4} : Set ℕ) ∧
            Module.finrank K ↥(bracketSubmodule ℒ (𝔏 g) (𝔏 g⁻¹)) = n ∧
            Module.finrank K L = 4 + n) := rfl

/-- Non-gr-simple small-support disjunction `(2) ∨ (3) ∨ (4)` from `\label{cardinal2}`. -/
def IsSmallSupportNonSimple : Prop :=
  IsSmallSupportTypeTwo ℒ 𝔏 ∨ IsSmallSupportTypeThree ℒ 𝔏 ∨ IsSmallSupportTypeFour ℒ 𝔏

theorem isSmallSupportNonSimple_def :
    IsSmallSupportNonSimple ℒ 𝔏 =
      (IsSmallSupportTypeTwo ℒ 𝔏 ∨ IsSmallSupportTypeThree ℒ 𝔏 ∨ IsSmallSupportTypeFour ℒ 𝔏) :=
  rfl

@[simp, grind =]
theorem isSmallSupportNonSimple_iff :
    IsSmallSupportNonSimple ℒ 𝔏 ↔
      IsSmallSupportTypeTwo ℒ 𝔏 ∨ IsSmallSupportTypeThree ℒ 𝔏 ∨ IsSmallSupportTypeFour ℒ 𝔏 :=
  Iff.rfl

end SmallSupportPredicates

/-! ### Dimension bounds on `[𝔏 g, 𝔏 g⁻¹]` and `[𝔏 g, 𝔏 g]` -/

section BracketFinrankBounds

variable {K L G : Type*} [Field K] [AddCommGroup L] [Module K L]
variable [CommGroup G]
variable {ℒ : ZMod 2 → Submodule K L} {𝔏 : G → Submodule K L}
variable [DirectSum.Decomposition ℒ] [LieSuperalgebra K ℒ]
variable [IsGroupGraded ℒ 𝔏] [IsMaximalLength ℒ 𝔏]

/-- If `dim(P) ≤ 1` and `dim(Q) ≤ 1` for finite-dimensional submodules `P, Q ≤ L`, then
`bracketSubmodule ℒ P Q` is finite-dimensional of `finrank ≤ 1`. -/
private lemma finite_and_finrank_bracket_le_one {P Q : Submodule K L}
    [Module.Finite K ↥P] [Module.Finite K ↥Q]
    (hP : Module.finrank K ↥P ≤ 1) (hQ : Module.finrank K ↥Q ≤ 1) :
    Module.Finite K ↥(bracketSubmodule ℒ P Q) ∧
      Module.finrank K ↥(bracketSubmodule ℒ P Q) ≤ 1 := by
  by_cases hPb : P = ⊥
  · subst hPb
    rw [bracketSubmodule_bot_left]
    exact ⟨inferInstance, by rw [finrank_bot]; omega⟩
  · by_cases hQb : Q = ⊥
    · subst hQb
      rw [bracketSubmodule_bot_right]
      exact ⟨inferInstance, by rw [finrank_bot]; omega⟩
    · obtain ⟨u, huP, hu0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hPb
      obtain ⟨v, hvQ, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hQb
      have hPspan : P = K ∙ u := by
        have hle : (K ∙ u) ≤ P := (Submodule.span_singleton_le_iff_mem u P).mpr huP
        let S : Submodule K ↥P := (K ∙ u).comap P.subtype
        have _ : Nontrivial ↥S :=
          ⟨⟨⟨⟨u, huP⟩, Submodule.mem_span_singleton_self u⟩, 0,
            fun h ↦ hu0 (congrArg Subtype.val (congrArg Subtype.val h))⟩⟩
        have hpos : 0 < Module.finrank K ↥S := Module.finrank_pos
        have hSle : Module.finrank K ↥S ≤ Module.finrank K ↥P := Submodule.finrank_le S
        have hStop : S = ⊤ := Submodule.eq_top_of_finrank_eq (by omega)
        exact (le_antisymm hle fun x hx ↦ (hStop ▸ trivial : (⟨x, hx⟩ : ↥P) ∈ S)).symm
      have hQspan : Q = K ∙ v := by
        have hle : (K ∙ v) ≤ Q := (Submodule.span_singleton_le_iff_mem v Q).mpr hvQ
        let S : Submodule K ↥Q := (K ∙ v).comap Q.subtype
        have _ : Nontrivial ↥S :=
          ⟨⟨⟨⟨v, hvQ⟩, Submodule.mem_span_singleton_self v⟩, 0,
            fun h ↦ hv0 (congrArg Subtype.val (congrArg Subtype.val h))⟩⟩
        have hpos : 0 < Module.finrank K ↥S := Module.finrank_pos
        have hSle : Module.finrank K ↥S ≤ Module.finrank K ↥Q := Submodule.finrank_le S
        have hStop : S = ⊤ := Submodule.eq_top_of_finrank_eq (by omega)
        exact (le_antisymm hle fun x hx ↦ (hStop ▸ trivial : (⟨x, hx⟩ : ↥Q) ∈ S)).symm
      have hB_le : bracketSubmodule ℒ P Q ≤ K ∙ LieSuperalgebra.bracket ℒ u v := by
        rw [bracketSubmodule_le_iff]
        intro x hx y hy
        rw [hPspan] at hx
        rw [hQspan] at hy
        rcases Submodule.mem_span_singleton.mp hx with ⟨a, rfl⟩
        rcases Submodule.mem_span_singleton.mp hy with ⟨b, rfl⟩
        change LieSuperalgebra.bracket ℒ (a • u) (b • v) ∈ K ∙ LieSuperalgebra.bracket ℒ u v
        rw [map_smul, map_smul, LinearMap.smul_apply, smul_smul]
        exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)
      have hB_eq : bracketSubmodule ℒ P Q = K ∙ LieSuperalgebra.bracket ℒ u v :=
        le_antisymm hB_le ((Submodule.span_singleton_le_iff_mem _ _).mpr
          (bracket_mem_bracketSubmodule ℒ huP hvQ))
      rw [hB_eq]
      refine ⟨inferInstance, ?_⟩
      by_cases hw : LieSuperalgebra.bracket ℒ u v = 0
      · rw [hw, Submodule.span_singleton_eq_bot.mpr rfl, finrank_bot]; omega
      · rw [finrank_span_singleton hw]

private lemma finite_sup_two_aux (A B : Submodule K L) [Module.Finite K ↥A] [Module.Finite K ↥B] :
    Module.Finite K ↥(A ⊔ B) := by
  let f : ZMod 2 → Submodule K L := fun i ↦ if i = 0 then A else B
  have _ : ∀ i : ZMod 2, Module.Finite K ↥(f i) := fun i ↦ by
    rcases eq_zero_or_eq_one i with rfl | rfl
    · change Module.Finite K ↥A; infer_instance
    · have h10 : (1 : ZMod 2) ≠ 0 := by decide
      have hf1 : f 1 = B := by simp [f, h10]
      rw [hf1]; infer_instance
  have heq : A ⊔ B = ⨆ i : ZMod 2, f i := by
    have h10 : (1 : ZMod 2) ≠ 0 := by decide
    refine le_antisymm (sup_le (le_iSup_of_le 0 (by simp [f]))
      (le_iSup_of_le 1 (by simp [f, h10])))
      (iSup_le fun i ↦ ?_)
    rcases eq_zero_or_eq_one i with rfl | rfl
    · simp [f]
    · simp [f, h10]
  rw [heq]
  infer_instance

/-- For any `g, h ∈ support 𝔏`, `[𝔏 g, 𝔏 h]` is finite-dimensional of `finrank ≤ 4`. -/
private lemma finite_and_finrank_bracket_le_four {g h : G}
    (hg : g ∈ support 𝔏) (hh : h ∈ support 𝔏) :
    Module.Finite K ↥(bracketSubmodule ℒ (𝔏 g) (𝔏 h)) ∧
      Module.finrank K ↥(bracketSubmodule ℒ (𝔏 g) (𝔏 h)) ≤ 4 := by
  have _ := IsMaximalLength.finite_piece (ℒ := ℒ) hg 0
  have _ := IsMaximalLength.finite_piece (ℒ := ℒ) hg 1
  have _ := IsMaximalLength.finite_piece (ℒ := ℒ) hh 0
  have _ := IsMaximalLength.finite_piece (ℒ := ℒ) hh 1
  have hb00 := finite_and_finrank_bracket_le_one (ℒ := ℒ)
    (IsMaximalLength.finrank_piece_le_one (ℒ := ℒ) hg 0)
    (IsMaximalLength.finrank_piece_le_one (ℒ := ℒ) hh 0)
  have hb01 := finite_and_finrank_bracket_le_one (ℒ := ℒ)
    (IsMaximalLength.finrank_piece_le_one (ℒ := ℒ) hg 0)
    (IsMaximalLength.finrank_piece_le_one (ℒ := ℒ) hh 1)
  have hb10 := finite_and_finrank_bracket_le_one (ℒ := ℒ)
    (IsMaximalLength.finrank_piece_le_one (ℒ := ℒ) hg 1)
    (IsMaximalLength.finrank_piece_le_one (ℒ := ℒ) hh 0)
  have hb11 := finite_and_finrank_bracket_le_one (ℒ := ℒ)
    (IsMaximalLength.finrank_piece_le_one (ℒ := ℒ) hg 1)
    (IsMaximalLength.finrank_piece_le_one (ℒ := ℒ) hh 1)
  have _ := hb00.1; have _ := hb01.1; have _ := hb10.1; have _ := hb11.1
  have hsplit : bracketSubmodule ℒ (𝔏 g) (𝔏 h) =
      (bracketSubmodule ℒ (𝔏 g ⊓ ℒ 0) (𝔏 h ⊓ ℒ 0) ⊔
        bracketSubmodule ℒ (𝔏 g ⊓ ℒ 0) (𝔏 h ⊓ ℒ 1)) ⊔
      (bracketSubmodule ℒ (𝔏 g ⊓ ℒ 1) (𝔏 h ⊓ ℒ 0) ⊔
        bracketSubmodule ℒ (𝔏 g ⊓ ℒ 1) (𝔏 h ⊓ ℒ 1)) := by
    conv_lhs =>
      rw [← IsGroupGraded.piece_zero_sup_one (ℒ := ℒ) (𝔏 := 𝔏) g,
        ← IsGroupGraded.piece_zero_sup_one (ℒ := ℒ) (𝔏 := 𝔏) h,
        bracketSubmodule_sup_left, bracketSubmodule_sup_right, bracketSubmodule_sup_right]
  let S₁ := bracketSubmodule ℒ (𝔏 g ⊓ ℒ 0) (𝔏 h ⊓ ℒ 0) ⊔
    bracketSubmodule ℒ (𝔏 g ⊓ ℒ 0) (𝔏 h ⊓ ℒ 1)
  let S₂ := bracketSubmodule ℒ (𝔏 g ⊓ ℒ 1) (𝔏 h ⊓ ℒ 0) ⊔
    bracketSubmodule ℒ (𝔏 g ⊓ ℒ 1) (𝔏 h ⊓ ℒ 1)
  have _ : Module.Finite K ↥S₁ := finite_sup_two_aux _ _
  have _ : Module.Finite K ↥S₂ := finite_sup_two_aux _ _
  have _ : Module.Finite K ↥(S₁ ⊔ S₂) := finite_sup_two_aux S₁ S₂
  have hfin : Module.Finite K ↥(bracketSubmodule ℒ (𝔏 g) (𝔏 h)) := by
    rw [hsplit]; exact ‹Module.Finite K ↥(S₁ ⊔ S₂)›
  have hr1 : Module.finrank K ↥S₁ ≤ 2 :=
    (Submodule.finrank_add_le_finrank_add_finrank _ _).trans (add_le_add hb00.2 hb01.2)
  have hr2 : Module.finrank K ↥S₂ ≤ 2 :=
    (Submodule.finrank_add_le_finrank_add_finrank _ _).trans (add_le_add hb10.2 hb11.2)
  have hr : Module.finrank K ↥(bracketSubmodule ℒ (𝔏 g) (𝔏 h)) ≤ 4 := by
    rw [hsplit]
    exact (Submodule.finrank_add_le_finrank_add_finrank S₁ S₂).trans (by omega)
  exact ⟨hfin, hr⟩

/-- Self-bracket `[𝔏 g, 𝔏 g]` for `g ∈ support 𝔏` is finite-dimensional of `finrank ≤ 3` because
`[𝔏 g ⊓ ℒ 0, 𝔏 g ⊓ ℒ 1] = [𝔏 g ⊓ ℒ 1, 𝔏 g ⊓ ℒ 0]`. -/
private lemma finite_and_finrank_self_bracket_le_three {g : G} (hg : g ∈ support 𝔏) :
    Module.Finite K ↥(bracketSubmodule ℒ (𝔏 g) (𝔏 g)) ∧
      Module.finrank K ↥(bracketSubmodule ℒ (𝔏 g) (𝔏 g)) ≤ 3 := by
  have _ := IsMaximalLength.finite_piece (ℒ := ℒ) hg 0
  have _ := IsMaximalLength.finite_piece (ℒ := ℒ) hg 1
  have hb00 := finite_and_finrank_bracket_le_one (ℒ := ℒ)
    (IsMaximalLength.finrank_piece_le_one (ℒ := ℒ) hg 0)
    (IsMaximalLength.finrank_piece_le_one (ℒ := ℒ) hg 0)
  have hb01 := finite_and_finrank_bracket_le_one (ℒ := ℒ)
    (IsMaximalLength.finrank_piece_le_one (ℒ := ℒ) hg 0)
    (IsMaximalLength.finrank_piece_le_one (ℒ := ℒ) hg 1)
  have hb11 := finite_and_finrank_bracket_le_one (ℒ := ℒ)
    (IsMaximalLength.finrank_piece_le_one (ℒ := ℒ) hg 1)
    (IsMaximalLength.finrank_piece_le_one (ℒ := ℒ) hg 1)
  have _ := hb00.1; have _ := hb01.1; have _ := hb11.1
  have hp0 : Superalgebra.IsGradedSubmodule ℒ (𝔏 g ⊓ ℒ 0) := fun p x hx ↦
    ⟨IsGroupGraded.graded_piece g p x hx.1, by
      by_cases hp : p = 0
      · subst hp; rw [proj_of_mem_same ℒ hx.2]; exact hx.2
      · rw [proj_of_mem_ne ℒ hx.2 (Ne.symm hp)]; exact zero_mem _⟩
  have hp1 : Superalgebra.IsGradedSubmodule ℒ (𝔏 g ⊓ ℒ 1) := fun p x hx ↦
    ⟨IsGroupGraded.graded_piece g p x hx.1, by
      by_cases hp : p = 1
      · subst hp; rw [proj_of_mem_same ℒ hx.2]; exact hx.2
      · rw [proj_of_mem_ne ℒ hx.2 (Ne.symm hp)]; exact zero_mem _⟩
  have h10_eq : bracketSubmodule ℒ (𝔏 g ⊓ ℒ 1) (𝔏 g ⊓ ℒ 0) =
      bracketSubmodule ℒ (𝔏 g ⊓ ℒ 0) (𝔏 g ⊓ ℒ 1) :=
    bracketSubmodule_comm ℒ hp1 hp0
  have hsplit : bracketSubmodule ℒ (𝔏 g) (𝔏 g) =
      (bracketSubmodule ℒ (𝔏 g ⊓ ℒ 0) (𝔏 g ⊓ ℒ 0) ⊔
        bracketSubmodule ℒ (𝔏 g ⊓ ℒ 0) (𝔏 g ⊓ ℒ 1)) ⊔
      bracketSubmodule ℒ (𝔏 g ⊓ ℒ 1) (𝔏 g ⊓ ℒ 1) := by
    conv_lhs =>
      rw [← IsGroupGraded.piece_zero_sup_one (ℒ := ℒ) (𝔏 := 𝔏) g,
        bracketSubmodule_sup_left, bracketSubmodule_sup_right, bracketSubmodule_sup_right,
        h10_eq]
    ac_rfl
  have hfin := (finite_and_finrank_bracket_le_four (ℒ := ℒ) hg hg).1
  let S₁ := bracketSubmodule ℒ (𝔏 g ⊓ ℒ 0) (𝔏 g ⊓ ℒ 0) ⊔
    bracketSubmodule ℒ (𝔏 g ⊓ ℒ 0) (𝔏 g ⊓ ℒ 1)
  have _ : Module.Finite K ↥S₁ := finite_sup_two_aux _ _
  have hr1 : Module.finrank K ↥S₁ ≤ 2 :=
    (Submodule.finrank_add_le_finrank_add_finrank _ _).trans (add_le_add hb00.2 hb01.2)
  have hr : Module.finrank K ↥(bracketSubmodule ℒ (𝔏 g) (𝔏 g)) ≤ 3 := by
    rw [hsplit]
    exact (Submodule.finrank_add_le_finrank_add_finrank S₁ _).trans (by have := hb11.2; omega)
  exact ⟨hfin, hr⟩

end BracketFinrankBounds

/-! ### Repaired small-support classification (`\label{cardinal2}`) -/

section CardinalTwo

variable {K L G : Type*} [Field K] [AddCommGroup L] [Module K L]
variable [CommGroup G] [DecidableEq G]
variable (ℒ : ZMod 2 → Submodule K L) (𝔏 : G → Submodule K L)
variable [DirectSum.Decomposition ℒ] [LieSuperalgebra K ℒ] [DirectSum.Decomposition 𝔏]
variable [IsGroupGraded ℒ 𝔏] [IsMaximalLength ℒ 𝔏]

private lemma finite_sup_two (A B : Submodule K L) [Module.Finite K ↥A] [Module.Finite K ↥B] :
    Module.Finite K ↥(A ⊔ B) := by
  let f : ZMod 2 → Submodule K L := fun i ↦ if i = 0 then A else B
  have _ : ∀ i : ZMod 2, Module.Finite K ↥(f i) := fun i ↦ by
    rcases eq_zero_or_eq_one i with rfl | rfl
    · change Module.Finite K ↥A; infer_instance
    · have h10 : (1 : ZMod 2) ≠ 0 := by decide
      have hf1 : f 1 = B := by simp [f, h10]
      rw [hf1]; infer_instance
  have heq : A ⊔ B = ⨆ i : ZMod 2, f i := by
    have h10 : (1 : ZMod 2) ≠ 0 := by decide
    refine le_antisymm (sup_le (le_iSup_of_le 0 (by simp [f]))
      (le_iSup_of_le 1 (by simp [f, h10])))
      (iSup_le fun i ↦ ?_)
    rcases eq_zero_or_eq_one i with rfl | rfl
    · simp [f]
    · simp [f, h10]
  rw [heq]
  infer_instance

private lemma finite_and_finrank_top_of_isCompl {A B : Submodule K L}
    [Module.Finite K ↥A] [Module.Finite K ↥B]
    (hsup : A ⊔ B = ⊤) (hdisj : Disjoint A B) :
    Module.Finite K L ∧ Module.finrank K L = Module.finrank K ↥A + Module.finrank K ↥B := by
  have _ : Module.Finite K ↥(A ⊔ B) := finite_sup_two A B
  have _ : Module.Finite K ↥(⊤ : Submodule K L) := hsup ▸ ‹Module.Finite K ↥(A ⊔ B)›
  have hfinL : Module.Finite K L := Module.Finite.equiv Submodule.topEquiv
  have hadd := Submodule.finrank_sup_add_finrank_inf_eq A B
  rw [hsup, hdisj.eq_bot, finrank_bot, add_zero, finrank_top] at hadd
  exact ⟨hfinL, hadd⟩

/-- Helper for Case `|Σ_G| = 2`, `dim 𝔏 g = 1`: constructs the Class (3) witness once
`𝔏 g ≤ I` for a proper nonzero graded ideal `I`. -/
private lemma type_three_of_dim_one_of_le
    (hZ : LieSuperalgebra.centerSubmodule ℒ = ⊥)
    (hone : 𝔏 1 = supportOneSubmodule ℒ 𝔏)
    (hcard2 : (support 𝔏).encard = 2)
    (hnot_simple : ¬ IsGrSimple ℒ 𝔏)
    {I : Submodule K L} (hI : IsGradedIdeal ℒ 𝔏 I) (hItop : I ≠ ⊤)
    {g : G} (hg : g ∈ support 𝔏) (hgi : g⁻¹ ∈ support 𝔏) (hne_inv : g ≠ g⁻¹)
    (hsup_pair : support 𝔏 = {g, g⁻¹})
    (hdim_g : Module.finrank K ↥(𝔏 g) = 1) (hdim_gi : Module.finrank K ↥(𝔏 g⁻¹) = 1)
    (hg_le_I : 𝔏 g ≤ I) :
    IsSmallSupportTypeThree ℒ 𝔏 := by
  have _ : Module.Finite K ↥(𝔏 g) := (finite_and_finrank_piece_eq_add (ℒ := ℒ) hg).1
  have _ : Module.Finite K ↥(𝔏 g⁻¹) := (finite_and_finrank_piece_eq_add (ℒ := ℒ) hgi).1
  have hone_eq : 𝔏 1 = bracketSubmodule ℒ (𝔏 g) (𝔏 g⁻¹) := by
    rw [hone, supportOneSubmodule_def]
    refine le_antisymm (iSup₂_le fun h hh ↦ ?_) (le_iSup₂_of_le g hg le_rfl)
    rw [hsup_pair] at hh
    rcases hh with rfl | rfl
    · exact le_rfl
    · rw [inv_inv, bracketSubmodule_comm ℒ (IsGroupGraded.graded_piece g⁻¹)
        (IsGroupGraded.graded_piece g)]
  have htop_decomp : bracketSubmodule ℒ (𝔏 g) (𝔏 g⁻¹) ⊔ 𝔏 g ⊔ 𝔏 g⁻¹ = ⊤ := by
    rw [eq_top_iff,
      ← DirectSum.IsInternal.submodule_iSup_eq_top (DirectSum.Decomposition.isInternal 𝔏)]
    refine iSup_le fun k ↦ ?_
    by_cases hk1 : k = 1
    · subst hk1; rw [hone_eq]; exact le_sup_of_le_left le_sup_left
    · by_cases hkbot : 𝔏 k = ⊥
      · rw [hkbot]; exact bot_le
      · have hksup : k ∈ support 𝔏 := ⟨hk1, hkbot⟩
        rw [hsup_pair] at hksup
        rcases hksup with rfl | rfl
        · exact le_sup_of_le_left le_sup_right
        · exact le_sup_right
  have h1_le_I : bracketSubmodule ℒ (𝔏 g) (𝔏 g⁻¹) ≤ I :=
    (bracketSubmodule_mono ℒ hg_le_I le_rfl).trans (hI.bracketSubmodule_le_left _)
  -- Show [𝔏 g, 𝔏 g] = ⊥ (lines 1394-1400 of main.tex):
  have hgg_bot : bracketSubmodule ℒ (𝔏 g) (𝔏 g) = ⊥ := by
    by_contra hgg_ne
    have hgg_le : bracketSubmodule ℒ (𝔏 g) (𝔏 g) ≤ 𝔏 (g * g) :=
      bracketSubmodule_grading_le ℒ 𝔏 g g
    have hgg_ne1 : g * g ≠ 1 := fun h1 ↦ hne_inv (eq_inv_of_mul_eq_one_right h1)
    have hgg_sup : g * g ∈ support 𝔏 :=
      ⟨hgg_ne1, fun hb ↦ hgg_ne (le_bot_iff.mp (hgg_le.trans hb.le))⟩
    rw [hsup_pair] at hgg_sup
    rcases hgg_sup with hgg_eq | hgg_eq
    · exact hg.1 (mul_left_cancel (hgg_eq.trans (mul_one g).symm))
    · -- g * g = g⁻¹, so ⊥ ≠ [𝔏 g, 𝔏 g] ≤ 𝔏 g⁻¹ (1-dimensional), hence [𝔏 g, 𝔏 g] = 𝔏 g⁻¹ ≤ I!
      have hsub_eq : bracketSubmodule ℒ (𝔏 g) (𝔏 g) = 𝔏 g⁻¹ := by
        have hle_gi : bracketSubmodule ℒ (𝔏 g) (𝔏 g) ≤ 𝔏 g⁻¹ := hgg_eq ▸ hgg_le
        obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hgg_ne
        let S : Submodule K ↥(𝔏 g⁻¹) := (bracketSubmodule ℒ (𝔏 g) (𝔏 g)).comap (𝔏 g⁻¹).subtype
        have _ : Nontrivial ↥S :=
          ⟨⟨⟨⟨x, hle_gi hx⟩, hx⟩, 0, fun h ↦ hx0 (congrArg Subtype.val (congrArg Subtype.val h))⟩⟩
        have hpos : 0 < Module.finrank K ↥S := Module.finrank_pos
        have hSle := Submodule.finrank_le S
        have hStop : S = ⊤ := Submodule.eq_top_of_finrank_eq (by omega)
        exact le_antisymm hle_gi fun y hy ↦ (hStop ▸ trivial : (⟨y, hy⟩ : ↥(𝔏 g⁻¹)) ∈ S)
      have hgi_le_I : 𝔏 g⁻¹ ≤ I :=
        hsub_eq ▸ (bracketSubmodule_mono ℒ hg_le_I le_rfl).trans (hI.bracketSubmodule_le_left _)
      exact hItop (eq_top_iff.mpr (htop_decomp ▸ sup_le (sup_le h1_le_I hg_le_I) hgi_le_I))
  -- Since Z(L) = ⊥ and [𝔏 g, 𝔏 g] = ⊥, [𝔏 g, 𝔏 g⁻¹] ≠ ⊥ (lines 1400-1402):
  have h1_ne : bracketSubmodule ℒ (𝔏 g) (𝔏 g⁻¹) ≠ ⊥ := by
    intro h1b
    obtain ⟨x, hxg, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hg.2
    apply hx0
    have hxZ : x ∈ LieSuperalgebra.centerSubmodule ℒ := by
      rw [LieSuperalgebra.mem_centerSubmodule_iff]
      intro y
      have hker : bracketSubmodule ℒ (𝔏 g) (𝔏 g⁻¹) ⊔ 𝔏 g ⊔ 𝔏 g⁻¹ ≤
          LinearMap.ker (LieSuperalgebra.bracket ℒ x) := by
        rw [h1b, bot_sup_eq]
        refine sup_le (fun z hz ↦ ?_) (fun z hz ↦ ?_)
        · exact (Submodule.mem_bot K).mp (hgg_bot ▸ bracket_mem_bracketSubmodule ℒ hxg hz)
        · exact (Submodule.mem_bot K).mp (h1b ▸ bracket_mem_bracketSubmodule ℒ hxg hz)
      exact hker (htop_decomp ▸ trivial)
    exact (Submodule.mem_bot K).mp (hZ ▸ hxZ)
  -- Since dim(𝔏 g) = dim(𝔏 g⁻¹) = 1 and [𝔏 g, 𝔏 g⁻¹] ≠ ⊥, dim([𝔏 g, 𝔏 g⁻¹]) = 1!
  have h1_fin_le : Module.Finite K ↥(bracketSubmodule ℒ (𝔏 g) (𝔏 g⁻¹)) ∧
      Module.finrank K ↥(bracketSubmodule ℒ (𝔏 g) (𝔏 g⁻¹)) ≤ 1 :=
    finite_and_finrank_bracket_le_one (ℒ := ℒ) hdim_g.le hdim_gi.le
  have _ := h1_fin_le.1
  have hdim_1 : Module.finrank K ↥(bracketSubmodule ℒ (𝔏 g) (𝔏 g⁻¹)) = 1 := by
    obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h1_ne
    have _ : Nontrivial ↥(bracketSubmodule ℒ (𝔏 g) (𝔏 g⁻¹)) :=
      ⟨⟨⟨x, hx⟩, 0, fun h ↦ hx0 (congrArg Subtype.val h)⟩⟩
    have hpos : 0 < Module.finrank K ↥(bracketSubmodule ℒ (𝔏 g) (𝔏 g⁻¹)) := Module.finrank_pos
    omega
  -- Show I ⊓ 𝔏 g⁻¹ = ⊥ (since dim 𝔏 g⁻¹ = 1 and I ≠ ⊤), hence I = [𝔏 g, 𝔏 g⁻¹] ⊔ 𝔏 g!
  have hI_gi_bot : I ⊓ 𝔏 g⁻¹ = ⊥ := by
    by_contra hne
    obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
    let S : Submodule K ↥(𝔏 g⁻¹) := (I ⊓ 𝔏 g⁻¹).comap (𝔏 g⁻¹).subtype
    have _ : Nontrivial ↥S :=
      ⟨⟨⟨⟨x, hx.2⟩, hx⟩, 0, fun h ↦ hx0 (congrArg Subtype.val (congrArg Subtype.val h))⟩⟩
    have hpos : 0 < Module.finrank K ↥S := Module.finrank_pos
    have hSle := Submodule.finrank_le S
    have hStop : S = ⊤ := Submodule.eq_top_of_finrank_eq (by omega)
    have hgi_le_I : 𝔏 g⁻¹ ≤ I := fun y hy ↦ ((hStop ▸ trivial : (⟨y, hy⟩ : ↥(𝔏 g⁻¹)) ∈ S)).1
    exact hItop (eq_top_iff.mpr (htop_decomp ▸ sup_le (sup_le h1_le_I hg_le_I) hgi_le_I))
  have hI_eq : I = bracketSubmodule ℒ (𝔏 g) (𝔏 g⁻¹) ⊔ 𝔏 g := by
    refine le_antisymm ?_ (sup_le h1_le_I hg_le_I)
    conv_lhs => rw [hI.eq_iSup_pieces]
    refine iSup_le fun k ↦ ?_
    refine (sup_le inf_le_left inf_le_left).trans ?_
    by_cases hk1 : k = 1
    · subst hk1; rw [hone_eq]; exact inf_le_right.trans le_sup_left
    · by_cases hkbot : 𝔏 k = ⊥
      · rw [hkbot, inf_bot_eq]; exact bot_le
      · have hksup : k ∈ support 𝔏 := ⟨hk1, hkbot⟩
        rw [hsup_pair] at hksup
        rcases hksup with rfl | rfl
        · exact inf_le_right.trans le_sup_right
        · rw [hI_gi_bot]; exact bot_le
  have hdisj_1_g : Disjoint (bracketSubmodule ℒ (𝔏 g) (𝔏 g⁻¹)) (𝔏 g) := by
    rw [← hone_eq, Submodule.disjoint_def]
    intro x hx1 hxg
    exact eq_zero_of_mem_of_mem_ne 𝔏 hg.1.symm hx1 hxg
  have hdisj_I_gi : Disjoint (bracketSubmodule ℒ (𝔏 g) (𝔏 g⁻¹) ⊔ 𝔏 g) (𝔏 g⁻¹) := by
    rw [← hI_eq, disjoint_iff, hI_gi_bot]
  have _ : Module.Finite K ↥(bracketSubmodule ℒ (𝔏 g) (𝔏 g⁻¹) ⊔ 𝔏 g) :=
    finite_sup_two (bracketSubmodule ℒ (𝔏 g) (𝔏 g⁻¹)) (𝔏 g)
  have hdim_I : Module.finrank K ↥(bracketSubmodule ℒ (𝔏 g) (𝔏 g⁻¹) ⊔ 𝔏 g) = 2 := by
    have hadd := Submodule.finrank_sup_add_finrank_inf_eq
      (bracketSubmodule ℒ (𝔏 g) (𝔏 g⁻¹)) (𝔏 g)
    rw [hdisj_1_g.eq_bot, finrank_bot, add_zero, hdim_1, hdim_g] at hadd
    exact hadd
  obtain ⟨hfinL, hdimL⟩ := finite_and_finrank_top_of_isCompl htop_decomp hdisj_I_gi
  rw [hdim_I, hdim_gi] at hdimL
  exact ⟨hcard2, hnot_simple, hfinL, hdimL, g, hg.1, hne_inv, hsup_pair,
    hI_eq ▸ hI, hdisj_1_g, hdim_I, htop_decomp, hdisj_I_gi⟩

/-- Repaired small-support classification (`\label{cardinal2}`): let `(L, ℒ, 𝔏)` be a symmetric
group-graded Lie superalgebra over a field `K` of maximal length, with `centerSubmodule ℒ = ⊥`,
`𝔏 1 = ∑_{g ∈ Σ_G} [𝔏 g, 𝔏 g⁻¹]`, nonempty connected support `Σ_G`, and `(support 𝔏).encard ≤ 2`.
Then `(L, ℒ, 𝔏)` is either gr-simple or belongs to one of the non-gr-simple classes (2), (3), or
(4). -/
theorem isGrSimple_or_smallSupport_of_encard_le_two [IsSymmetricSupport ℒ 𝔏]
    (hZ : LieSuperalgebra.centerSubmodule ℒ = ⊥)
    (hone : 𝔏 1 = supportOneSubmodule ℒ 𝔏)
    (hne_sup : (support 𝔏).Nonempty)
    (hcard : (support 𝔏).encard ≤ 2)
    (hconn : ∀ g ∈ support 𝔏, ∀ g' ∈ support 𝔏, IsConnected (support 𝔏) g g') :
    IsGrSimple ℒ 𝔏 ∨ IsSmallSupportNonSimple ℒ 𝔏 := by
  by_cases hsimple : IsGrSimple ℒ 𝔏
  · exact Or.inl hsimple
  · right
    have hder_ne : LieSuperalgebra.derivedSubmodule ℒ ≠ ⊥ := by
      intro hder
      rcases hne_sup with ⟨g₀, hg₀⟩
      obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hg₀.2
      apply hx0
      have hxZ : x ∈ LieSuperalgebra.centerSubmodule ℒ := by
        rw [LieSuperalgebra.mem_centerSubmodule_iff]
        intro y
        exact (Submodule.mem_bot K).mp
          (hder ▸ LieSuperalgebra.bracket_mem_derivedSubmodule ℒ x y)
      exact (Submodule.mem_bot K).mp (hZ ▸ hxZ)
    have hex_ideal : ∃ I : Submodule K L, IsGradedIdeal ℒ 𝔏 I ∧ I ≠ ⊥ ∧ I ≠ ⊤ := by
      by_contra hall
      push Not at hall
      exact hsimple ⟨hder_ne, fun I hI ↦ by
        by_cases hb : I = ⊥
        · exact Or.inl hb
        · exact Or.inr (hall I hI hb)⟩
    rcases hex_ideal with ⟨I, hI, hIne, hItop⟩
    have hex_par : ∃ (i₀ : ZMod 2) (g₀ : G), g₀ ∈ idealParitySupport ℒ 𝔏 I i₀ := by
      by_contra hemp
      push Not at hemp
      apply hIne
      apply eq_bot_of_isGradedIdeal_le_one ℒ 𝔏 hZ hone hI
      rw [eq_one_sup_idealParitySupport hI]
      have h0 : (⨆ h ∈ idealParitySupport ℒ 𝔏 I 0, 𝔏 h ⊓ ℒ 0) = ⊥ :=
        eq_bot_iff.mpr (iSup₂_le fun h hh ↦ (hemp 0 h hh).elim)
      have h1 : (⨆ h ∈ idealParitySupport ℒ 𝔏 I 1, 𝔏 h ⊓ ℒ 1) = ⊥ :=
        eq_bot_iff.mpr (iSup₂_le fun h hh ↦ (hemp 1 h hh).elim)
      rw [h0, h1, sup_bot_eq, sup_bot_eq]
      exact sup_le (inf_le_left.trans inf_le_right) (inf_le_left.trans inf_le_right)
    -- Split on `(support 𝔏).encard = 1` vs `(support 𝔏).encard = 2`:
    have hpos_card : 1 ≤ (support 𝔏).encard := Set.one_le_encard_iff_nonempty.mpr hne_sup
    have hcard_cases : (support 𝔏).encard = 1 ∨ (support 𝔏).encard = 2 := by
      rcases hne_sup with ⟨g, hg⟩
      by_cases hex2 : ∃ h ∈ support 𝔏, h ≠ g
      · right
        rcases hex2 with ⟨h, hh, hne_gh⟩
        have hge2 : (2 : ENat) ≤ (support 𝔏).encard := by
          have hpair_eq : ({g, h} : Set G).encard = 2 := Set.encard_pair hne_gh.symm
          rw [← hpair_eq]
          exact Set.encard_le_encard (by intro x hx; rcases hx with rfl | rfl <;> assumption)
        exact le_antisymm hcard hge2
      · left
        push Not at hex2
        have hsub : support 𝔏 = {g} :=
          Set.Subset.antisymm (fun x hx ↦ hex2 x hx) (Set.singleton_subset_iff.mpr hg)
        rw [hsub, Set.encard_singleton]
    rcases hcard_cases with hcard1 | hcard2
    · -- Case |Σ_G| = 1: Class (2)
      left
      obtain ⟨g, hsup_eq⟩ := Set.encard_eq_one.mp hcard1
      have hg : g ∈ support 𝔏 := hsup_eq ▸ Set.mem_singleton g
      have hgi : g⁻¹ ∈ support 𝔏 := IsSymmetricSupport.inv_mem_support ℒ hg
      have hg_inv : g = g⁻¹ := (Set.mem_singleton_iff.mp (hsup_eq ▸ hgi)).symm
      have hone_eq : 𝔏 1 = bracketSubmodule ℒ (𝔏 g) (𝔏 g) := by
        rw [hone, supportOneSubmodule_def]
        refine le_antisymm (iSup₂_le fun h hh ↦ ?_) ?_
        · have hhg : h = g := Set.mem_singleton_iff.mp (hsup_eq ▸ hh)
          subst hhg
          rw [← hg_inv]
        · have hm : bracketSubmodule ℒ (𝔏 g) (𝔏 g⁻¹) ≤
              ⨆ h ∈ support 𝔏, bracketSubmodule ℒ (𝔏 h) (𝔏 h⁻¹) :=
            le_iSup₂_of_le g hg le_rfl
          rwa [← hg_inv] at hm
      have htop_decomp : bracketSubmodule ℒ (𝔏 g) (𝔏 g) ⊔ 𝔏 g = ⊤ := by
        rw [eq_top_iff,
          ← DirectSum.IsInternal.submodule_iSup_eq_top (DirectSum.Decomposition.isInternal 𝔏)]
        refine iSup_le fun k ↦ ?_
        by_cases hk1 : k = 1
        · subst hk1; rw [hone_eq]; exact le_sup_left
        · by_cases hkbot : 𝔏 k = ⊥
          · rw [hkbot]; exact bot_le
          · have hkg : k = g := Set.mem_singleton_iff.mp (hsup_eq ▸ (⟨hk1, hkbot⟩ : k ∈ support 𝔏))
            subst hkg; exact le_sup_right
      have hdisj_1_g : Disjoint (bracketSubmodule ℒ (𝔏 g) (𝔏 g)) (𝔏 g) := by
        rw [← hone_eq, Submodule.disjoint_def]
        intro x hx1 hxg
        exact eq_zero_of_mem_of_mem_ne 𝔏 hg.1.symm hx1 hxg
      -- Exclude dim(𝔏 g) = 1 (lines 1369-1375):
      rcases finrank_piece_eq_one_or_two (ℒ := ℒ) hg with ⟨hnot_both, hdim1, _⟩ | ⟨_, hdim2, _⟩
      · exfalso
        rcases hex_par with ⟨i₀, g₀, hg₀_par, hg₀_ne⟩
        have hg₀_sup : g₀ ∈ support 𝔏 := paritySupport_subset_support ℒ 𝔏 i₀ hg₀_par
        have hg₀_eq : g₀ = g := Set.mem_singleton_iff.mp (hsup_eq ▸ hg₀_sup)
        subst hg₀_eq
        have hg_le_I : 𝔏 g₀ ≤ I := by
          have hpiece_le : 𝔏 g₀ ⊓ ℒ i₀ ≤ I :=
            (eq_piece_of_ne_bot_of_le (ℒ := ℒ) hg hg₀_ne inf_le_right).symm.le.trans inf_le_left
          rw [← IsGroupGraded.piece_zero_sup_one (ℒ := ℒ) (𝔏 := 𝔏) g₀]
          rcases eq_zero_or_eq_one i₀ with rfl | rfl
          · have h1b : 𝔏 g₀ ⊓ ℒ 1 = ⊥ := by
              by_contra hne; exact hnot_both ⟨hg₀_par, hg.1, hne⟩
            rw [h1b, sup_bot_eq]; exact hpiece_le
          · have h0b : 𝔏 g₀ ⊓ ℒ 0 = ⊥ := by
              by_contra hne; exact hnot_both ⟨⟨hg.1, hne⟩, hg₀_par⟩
            rw [h0b, bot_sup_eq]; exact hpiece_le
        have h1_le_I : bracketSubmodule ℒ (𝔏 g₀) (𝔏 g₀) ≤ I :=
          (bracketSubmodule_mono ℒ hg_le_I le_rfl).trans (hI.bracketSubmodule_le_left _)
        exact hItop (eq_top_iff.mpr (htop_decomp ▸ sup_le h1_le_I hg_le_I))
      · -- dim(𝔏 g) = 2: show 1 ≤ dim([𝔏 g, 𝔏 g]) ≤ 3!
        have _ : Module.Finite K ↥(𝔏 g) := (finite_and_finrank_piece_eq_add (ℒ := ℒ) hg).1
        obtain ⟨hB_fin, hB_le3⟩ := finite_and_finrank_self_bracket_le_three (ℒ := ℒ) hg
        have _ := hB_fin
        have hB_ne : bracketSubmodule ℒ (𝔏 g) (𝔏 g) ≠ ⊥ := by
          intro hBb
          obtain ⟨x, hxg, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hg.2
          apply hx0
          have hxZ : x ∈ LieSuperalgebra.centerSubmodule ℒ := by
            rw [LieSuperalgebra.mem_centerSubmodule_iff]
            intro y
            have hker : bracketSubmodule ℒ (𝔏 g) (𝔏 g) ⊔ 𝔏 g ≤
                LinearMap.ker (LieSuperalgebra.bracket ℒ x) := by
              rw [hBb, bot_sup_eq]
              intro z hz
              exact (Submodule.mem_bot K).mp (hBb ▸ bracket_mem_bracketSubmodule ℒ hxg hz)
            exact hker (htop_decomp ▸ trivial)
          exact (Submodule.mem_bot K).mp (hZ ▸ hxZ)
        obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hB_ne
        have _ : Nontrivial ↥(bracketSubmodule ℒ (𝔏 g) (𝔏 g)) :=
          ⟨⟨⟨x, hx⟩, 0, fun h ↦ hx0 (congrArg Subtype.val h)⟩⟩
        have hB_pos : 0 < Module.finrank K ↥(bracketSubmodule ℒ (𝔏 g) (𝔏 g)) := Module.finrank_pos
        obtain ⟨hfinL, hdimL⟩ := finite_and_finrank_top_of_isCompl htop_decomp hdisj_1_g
        let n := Module.finrank K ↥(bracketSubmodule ℒ (𝔏 g) (𝔏 g))
        have hn_mem : n ∈ ({1, 2, 3} : Set ℕ) := by
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
          omega
        exact ⟨hcard1, hsimple, hfinL, g, hg.1, hg_inv, hsup_eq, htop_decomp, hdisj_1_g,
          hdim2, n, hn_mem, rfl, by omega⟩
    · -- Case |Σ_G| = 2: since Σ_G is connected, show Σ_G = {g₀, g₀⁻¹} with g₀ ≠ g₀⁻¹!
      right
      rcases hex_par with ⟨i₀, g₀, hg₀_par, hg₀_ne⟩
      have hg₀ : g₀ ∈ support 𝔏 := paritySupport_subset_support ℒ 𝔏 i₀ hg₀_par
      have hg₀i : g₀⁻¹ ∈ support 𝔏 := IsSymmetricSupport.inv_mem_support ℒ hg₀
      -- Prove g₀ ≠ g₀⁻¹ using |Σ_G| = 2 and Σ_G-connectedness!
      have hg₀_ne_inv : g₀ ≠ g₀⁻¹ := by
        intro heq_inv
        -- Pick h ∈ Σ_G \ {g₀} (exists since |Σ_G| = 2):
        have hex_h : ∃ h ∈ support 𝔏, h ≠ g₀ := by
          by_contra hall
          push Not at hall
          have hsub : support 𝔏 = {g₀} :=
            Set.Subset.antisymm (fun x hx ↦ hall x hx) (Set.singleton_subset_iff.mpr hg₀)
          rw [hsub, Set.encard_singleton] at hcard2
          exact (by decide : (1 : ENat) ≠ 2) hcard2
        rcases hex_h with ⟨h, hh, hne_h⟩
        have hsup_pair_h : support 𝔏 = {g₀, h} := by
          symm
          apply ((Set.finite_singleton h).insert g₀).eq_of_subset_of_encard_le
          · intro x hx; rcases hx with rfl | rfl <;> assumption
          · rw [hcard2, Set.encard_pair hne_h.symm]
        -- Connect g₀ to h via gs:
        obtain ⟨_, _, gs, hne_gs, hmem_gs, hhead_gs, hpref_gs, hprod_gs⟩ :=
          hconn g₀ hg₀ h hh
        cases gs with
        | nil => exact absurd rfl hne_gs
        | cons a rest =>
          have ha : a = g₀ := by simpa using hhead_gs
          subst a
          cases rest with
          | nil =>
            simp only [List.prod_cons, List.prod_nil, mul_one] at hprod_gs
            rcases hprod_gs with hp | hp
            · exact hne_h hp.symm
            · exact hne_h (by rw [← inv_inv h, ← hp, ← heq_inv])
          | cons b tail =>
            have hb_sup : b ∈ support 𝔏 := hmem_gs b (List.mem_cons_of_mem g₀ List.mem_cons_self)
            have hgb_sup : g₀ * b ∈ support 𝔏 := by
              by_cases ht : tail = []
              · subst ht
                simp only [List.prod_cons, List.prod_nil, mul_one] at hprod_gs
                rcases hprod_gs with hp | hp
                · exact hp ▸ hh
                · exact hp ▸ IsSymmetricSupport.inv_mem_support ℒ hh
              · have h2 := hpref_gs 2 (by omega) (by
                  simp only [List.length_cons]
                  have := List.length_pos_of_ne_nil ht
                  omega)
                simpa using h2
            have hgb_ne1 : g₀ * b ≠ 1 := hgb_sup.1
            rw [hsup_pair_h] at hb_sup hgb_sup
            rcases hb_sup with hb_eq | rfl
            · subst b
              exact hgb_ne1 (by nth_rw 2 [heq_inv]; exact mul_inv_cancel g₀)
            · rcases hgb_sup with h1 | h2
              · exact hh.1 (mul_left_cancel (h1.trans (mul_one g₀).symm))
              · exact hg₀.1 (mul_right_cancel (h2.trans (one_mul b).symm))
      have hsup_pair : support 𝔏 = {g₀, g₀⁻¹} := by
        symm
        apply ((Set.finite_singleton g₀⁻¹).insert g₀).eq_of_subset_of_encard_le
        · intro x hx; rcases hx with rfl | rfl <;> assumption
        · rw [hcard2, Set.encard_pair hg₀_ne_inv]
      have hpiece_le_I : 𝔏 g₀ ⊓ ℒ i₀ ≤ I :=
        (eq_piece_of_ne_bot_of_le (ℒ := ℒ) hg₀ hg₀_ne inf_le_right).symm.le.trans inf_le_left
      -- Now split on dim(𝔏 g₀) = 1 vs dim(𝔏 g₀) = 2 via `\label{dimen1o2}`:
      rcases finrank_piece_eq_one_or_two (ℒ := ℒ) hg₀ with
          ⟨hnot_both, hdim_g, hdim_gi⟩ | ⟨_, hdim_g2, hdim_gi2⟩
      · -- dim(𝔏 g₀) = dim(𝔏 g₀⁻¹) = 1: Class (3)
        left
        have hg₀_le_I : 𝔏 g₀ ≤ I := by
          rw [← IsGroupGraded.piece_zero_sup_one (ℒ := ℒ) (𝔏 := 𝔏) g₀]
          rcases eq_zero_or_eq_one i₀ with rfl | rfl
          · have h1b : 𝔏 g₀ ⊓ ℒ 1 = ⊥ := by
              by_contra hne; exact hnot_both ⟨hg₀_par, hg₀.1, hne⟩
            rw [h1b, sup_bot_eq]; exact hpiece_le_I
          · have h0b : 𝔏 g₀ ⊓ ℒ 0 = ⊥ := by
              by_contra hne; exact hnot_both ⟨⟨hg₀.1, hne⟩, hg₀_par⟩
            rw [h0b, bot_sup_eq]; exact hpiece_le_I
        exact type_three_of_dim_one_of_le ℒ 𝔏 hZ hone hcard2 hsimple hI hItop hg₀ hg₀i
          hg₀_ne_inv hsup_pair hdim_g hdim_gi hg₀_le_I
      · -- dim(𝔏 g₀) = dim(𝔏 g₀⁻¹) = 2: Class (4)
        right
        have _ : Module.Finite K ↥(𝔏 g₀) := (finite_and_finrank_piece_eq_add (ℒ := ℒ) hg₀).1
        have _ : Module.Finite K ↥(𝔏 g₀⁻¹) := (finite_and_finrank_piece_eq_add (ℒ := ℒ) hg₀i).1
        have hone_eq : 𝔏 1 = bracketSubmodule ℒ (𝔏 g₀) (𝔏 g₀⁻¹) := by
          rw [hone, supportOneSubmodule_def]
          refine le_antisymm (iSup₂_le fun h hh ↦ ?_) (le_iSup₂_of_le g₀ hg₀ le_rfl)
          rw [hsup_pair] at hh
          rcases hh with rfl | rfl
          · exact le_rfl
          · rw [inv_inv, bracketSubmodule_comm ℒ (IsGroupGraded.graded_piece g₀⁻¹)
              (IsGroupGraded.graded_piece g₀)]
        have htop_decomp : bracketSubmodule ℒ (𝔏 g₀) (𝔏 g₀⁻¹) ⊔ 𝔏 g₀ ⊔ 𝔏 g₀⁻¹ = ⊤ := by
          rw [eq_top_iff,
            ← DirectSum.IsInternal.submodule_iSup_eq_top (DirectSum.Decomposition.isInternal 𝔏)]
          refine iSup_le fun k ↦ ?_
          by_cases hk1 : k = 1
          · subst hk1; rw [hone_eq]; exact le_sup_of_le_left le_sup_left
          · by_cases hkbot : 𝔏 k = ⊥
            · rw [hkbot]; exact bot_le
            · have hksup : k ∈ support 𝔏 := ⟨hk1, hkbot⟩
              rw [hsup_pair] at hksup
              rcases hksup with rfl | rfl
              · exact le_sup_of_le_left le_sup_right
              · exact le_sup_right
        have hdisj_g_gi : Disjoint (𝔏 g₀) (𝔏 g₀⁻¹) := by
          rw [Submodule.disjoint_def]
          intro x hxg hxgi
          exact eq_zero_of_mem_of_mem_ne 𝔏 hg₀_ne_inv hxg hxgi
        have hdisj_1_sum : Disjoint (bracketSubmodule ℒ (𝔏 g₀) (𝔏 g₀⁻¹)) (𝔏 g₀ ⊔ 𝔏 g₀⁻¹) := by
          rw [← hone_eq, Submodule.disjoint_def]
          intro x hx1 hxsum
          rcases Submodule.mem_sup.mp hxsum with ⟨a, ha, b, hb, hab⟩
          have hdec := congrArg (fun z : L ↦ (DirectSum.decompose 𝔏 z 1 : L)) hab.symm
          rw [DirectSum.decompose_add, DirectSum.add_apply, Submodule.coe_add,
            DirectSum.decompose_of_mem_same 𝔏 hx1,
            DirectSum.decompose_of_mem_ne 𝔏 ha hg₀.1,
            DirectSum.decompose_of_mem_ne 𝔏 hb hg₀i.1, add_zero] at hdec
          exact hdec
        obtain ⟨hB_fin, hB_le4⟩ := finite_and_finrank_bracket_le_four (ℒ := ℒ) hg₀ hg₀i
        have _ := hB_fin
        have _ : Module.Finite K ↥(𝔏 g₀ ⊔ 𝔏 g₀⁻¹) := finite_sup_two (𝔏 g₀) (𝔏 g₀⁻¹)
        have hdim_sum : Module.finrank K ↥(𝔏 g₀ ⊔ 𝔏 g₀⁻¹) = 4 := by
          have hadd := Submodule.finrank_sup_add_finrank_inf_eq (𝔏 g₀) (𝔏 g₀⁻¹)
          rw [hdisj_g_gi.eq_bot, finrank_bot, add_zero, hdim_g2, hdim_gi2] at hadd
          exact hadd
        have htop_assoc : bracketSubmodule ℒ (𝔏 g₀) (𝔏 g₀⁻¹) ⊔ (𝔏 g₀ ⊔ 𝔏 g₀⁻¹) = ⊤ := by
          rwa [← sup_assoc]
        obtain ⟨hfinL, hdimL⟩ := finite_and_finrank_top_of_isCompl htop_assoc hdisj_1_sum
        let n := Module.finrank K ↥(bracketSubmodule ℒ (𝔏 g₀) (𝔏 g₀⁻¹))
        have hn_mem : n ∈ ({0, 1, 2, 3, 4} : Set ℕ) := by
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
          omega
        exact ⟨hcard2, hsimple, hfinL, g₀, hg₀.1, hg₀_ne_inv, hsup_pair, htop_decomp,
          hdisj_1_sum, hdisj_g_gi, hdim_g2, hdim_gi2, n, hn_mem, rfl, by omega⟩

end CardinalTwo

end Papers.arxiv_2403_08494
