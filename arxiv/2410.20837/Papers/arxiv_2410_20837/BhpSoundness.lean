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

public import Papers.arxiv_2410_20837.Betweenness
public import Papers.arxiv_2410_20837.BhCalculus
public import Mathlib.NumberTheory.Real.Irrational

import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Order.ConditionallyCompleteLattice.Basic

/-!
# Modal Dedekind Completeness Soundness and Rational Locality Theory

This module formalizes Section 7.3 (soundness of the modal Dedekind completeness axiom `(D)` on
`CDLBWE`) and the first half of Section 7.4 (rational-model locality sets `Λ_x`, `Σ_x`, `Π_x`,
iterated convexity `C C φ → C φ` on `LBWE`, finite disjunction splitting at irrational cuts, and
`Bh+`-consistency of `Λ_x ∪ Π_x`) of `arXiv:2410.20837v1`, under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Main declarations

- `BhFormula.disjList`, `BhFormula.satisfies_exAbbr_iff_of_isLBWE`,
  `BhFormula.satisfies_allAbbr_iff_of_isLBWE`: finite disjunctions and global existential/universal
  modality semantics on `LBWE`.
- `validOnFrame_axDFormula_of_isCDLBWE`, `validOnFrame_axD_of_isCDLBWE`: validity of `(D)` in
  `CDLBWE` (Lemma 7.13).
- `validOnFrame_conv_conv_imp_conv_of_isLBWE`,
  `validOnFrame_conv_conv_var_imp_conv_var_of_isLBWE`: validity of `C C φ → C φ` in `LBWE`
  (Lemma 7.17, `lem:CCp->Cp`).
- `IsLocalAt`, `lambdaSet`, `sigmaSet`, `sigmaSetLiteral`, `piSet`, `IsSoundWrtModel`: rational
  locality sets and soundness with respect to a model.
- `sigmaSet_subset_lambdaSet`, `top_mem_lambdaSet`, `and_mem_lambdaSet`, `conjList_mem_lambdaSet`,
  `neg_nom_mem_lambdaSet`, `not_bhpProvable_imp_bot_of_mem_lambdaSet`, `consistent_lambdaSet`:
  structural and consistency properties of `Λ_x` and `Σ_x` (Lemma 7.16, `lem:4-properties`).
- `exists_mem_sigmaSet_of_disjBmod_local`: Dedekind-cut finite disjunction lemma for rational
  models (Lemma 7.18, `lem:for-completeness-of-R`).
- `not_bhpProvable_imp_disjBmod`, `consistent_lambdaSet_union_piSet`: `Bh+`-consistency of
  `Λ_x ∪ Π_x` at irrational points (Corollary 7.19).
-/

public section

namespace Papers.arxiv_2410_20837

universe u v w

/-! ### Private order-betweenness helpers -/

private lemma betweenOfLt_of_lt {α : Type*} [LT α] {x y z : α} (hxy : x < y) (hyz : y < z) :
    betweenOfLt x y z :=
  (betweenOfLt_iff x y z).mpr (Or.inl ⟨hxy, hyz⟩)

private lemma betweenOfLt_of_gt {α : Type*} [LT α] {x y z : α} (hzy : z < y) (hyx : y < x) :
    betweenOfLt x y z :=
  (betweenOfLt_iff x y z).mpr (Or.inr ⟨hzy, hyx⟩)

private lemma betweenOfLt_symm {α : Type*} [LT α] {x y z : α} (h : betweenOfLt x y z) :
    betweenOfLt z y x := by
  rw [betweenOfLt_iff] at h ⊢
  exact h.symm

/-! ### Finite disjunctions and `exAbbr` / `allAbbr` semantics on `LBWE` -/

namespace BhFormula

section DisjListAndModalAbbr

variable {P : Type u} {Ω : Type v} {W : Type w}

/-- Finite disjunction of a list of `BhFormula`s, defaulting to `⊥` on the empty list. -/
def disjList : List (BhFormula P Ω) → BhFormula P Ω
  | [] => .bot
  | φ :: l => φ.or (disjList l)

lemma disjList_def (l : List (BhFormula P Ω)) :
    disjList l = match l with | [] => .bot | φ :: tl => φ.or (disjList tl) := by
  cases l <;> rfl

@[simp, grind =] theorem disjList_nil : disjList ([] : List (BhFormula P Ω)) = .bot := by rfl

@[simp, grind =] theorem disjList_cons (φ : BhFormula P Ω) (l : List (BhFormula P Ω)) :
    disjList (φ :: l) = φ.or (disjList l) := by rfl

@[simp, grind =] theorem satisfies_disjList_iff {B : W → W → W → Prop} {propVal : P → Set W}
    {nomVal : Ω → W} {w : W} (l : List (BhFormula P Ω)) :
    (disjList l).Satisfies B propVal nomVal w ↔
      ∃ φ ∈ l, φ.Satisfies B propVal nomVal w := by
  induction l with
  | nil => simp
  | cons φ tl ih => simp [ih]

@[simp, grind =] theorem propEval_disjList {v : BhFormula P Ω → Prop}
    (l : List (BhFormula P Ω)) :
    propEval v (disjList l) ↔ ∃ φ ∈ l, propEval v φ := by
  induction l with
  | nil => simp
  | cons φ tl ih => simp [ih]

/-- On any `LBWE` frame, the definitional abbreviation `exAbbr φ := ⟨B⟩(φ, ⊤) ∨ φ` coincides with
the global existential modality `∃ u, u ⊨ φ`. -/
theorem satisfies_exAbbr_iff_of_isLBWE {B : W → W → W → Prop} (h : IsLBWE B)
    (propVal : P → Set W) (nomVal : Ω → W) (w : W) (φ : BhFormula P Ω) :
    (exAbbr φ).Satisfies B propVal nomVal w ↔ ∃ u : W, φ.Satisfies B propVal nomVal u := by
  simp only [satisfies_exAbbr]
  refine ⟨?_, ?_⟩
  · rintro (⟨u, _, hu, _⟩ | hw)
    · exact ⟨u, hu⟩
    · exact ⟨w, hw⟩
  · rintro ⟨u, hu⟩
    by_cases hwu : w = u
    · subst hwu
      exact Or.inr hu
    · obtain ⟨y, hwy⟩ := (h.exists_to_one_side hwu).1
      exact Or.inl ⟨u, y, hu, hwy⟩

/-- On any `LBWE` frame, the definitional abbreviation `allAbbr φ := ¬ E (¬ φ)` coincides with the
global universal modality `∀ u, u ⊨ φ`. -/
theorem satisfies_allAbbr_iff_of_isLBWE {B : W → W → W → Prop} (h : IsLBWE B)
    (propVal : P → Set W) (nomVal : Ω → W) (w : W) (φ : BhFormula P Ω) :
    (allAbbr φ).Satisfies B propVal nomVal w ↔ ∀ u : W, φ.Satisfies B propVal nomVal u := by
  rw [allAbbr_def, satisfies_neg, satisfies_exAbbr_iff_of_isLBWE h]
  push Not
  simp

end DisjListAndModalAbbr

end BhFormula

/-! ### Validity of the modal Dedekind completeness axiom `(D)` on `CDLBWE` (Lemma 7.13) -/

section SoundnessOfAxD

variable {P : Type u} {Ω : Type v} {W : Type w}

private lemma exists_cut_point_of_lt [ConditionallyCompleteLinearOrder W] {X Y : Set W}
    {x₁ x y₁ y₂ : W} (hx₁ : x₁ ∈ X) (hx : x ∈ X) (hxx₁ : x₁ < x)
    (hy₁ : y₁ ∈ Y) (hy₂ : y₂ ∈ Y) (hy₁₂ : y₁ < y₂)
    (hlt : ∀ u ∈ X, ∀ v ∈ Y, u < v) :
    ∃ z₀ : W,
      (∃ a ∈ X, ∃ b ∈ Y, betweenOfLt a z₀ b) ∧
      (¬ ∃ a ∈ X, ∃ b ∈ X, betweenOfLt a z₀ b) ∧
      (¬ ∃ a ∈ Y, ∃ b ∈ Y, betweenOfLt a z₀ b) := by
  have hXne : X.Nonempty := ⟨x, hx⟩
  have hXbdd : BddAbove X := ⟨y₁, fun u hu ↦ (hlt u hu y₁ hy₁).le⟩
  let z₀ : W := sSup X
  refine ⟨z₀, ?_, ?_, ?_⟩
  · have hx₁z : x₁ < z₀ := lt_of_lt_of_le hxx₁ (le_csSup hXbdd hx)
    have hzy₂ : z₀ < y₂ :=
      lt_of_le_of_lt (csSup_le hXne fun u hu ↦ (hlt u hu y₁ hy₁).le) hy₁₂
    exact ⟨x₁, hx₁, y₂, hy₂, betweenOfLt_of_lt hx₁z hzy₂⟩
  · rintro ⟨a, ha, b, hb, hab⟩
    rcases (betweenOfLt_iff a z₀ b).mp hab with ⟨_, hzb⟩ | ⟨_, hza⟩
    · exact not_lt_of_ge (le_csSup hXbdd hb) hzb
    · exact not_lt_of_ge (le_csSup hXbdd ha) hza
  · rintro ⟨a, ha, b, hb, hab⟩
    rcases (betweenOfLt_iff a z₀ b).mp hab with ⟨haz, _⟩ | ⟨hbz, _⟩
    · exact not_lt_of_ge (csSup_le hXne fun u hu ↦ (hlt u hu a ha).le) haz
    · exact not_lt_of_ge (csSup_le hXne fun u hu ↦ (hlt u hu b hb).le) hbz

private lemma exists_cut_point_of_disjoint_convex [ConditionallyCompleteLinearOrder W]
    {X Y : Set W} {x₁ x x₂ y₁ y y₂ : W}
    (hx₁ : x₁ ∈ X) (hx₂ : x₂ ∈ X) (hxx₁ : x₁ < x) (hxx₂ : x < x₂)
    (hy₁ : y₁ ∈ Y) (hy₂ : y₂ ∈ Y) (hyy₁ : y₁ < y) (hyy₂ : y < y₂)
    (hconvX : ∀ ⦃a u b : W⦄, a ∈ X → b ∈ X → a < u → u < b → u ∈ X)
    (hconvY : ∀ ⦃a u b : W⦄, a ∈ Y → b ∈ Y → a < u → u < b → u ∈ Y)
    (hdisj : ∀ u : W, u ∈ X → u ∈ Y → False) :
    ∃ z₀ : W,
      (∃ a ∈ X, ∃ b ∈ Y, betweenOfLt a z₀ b) ∧
      (¬ ∃ a ∈ X, ∃ b ∈ X, betweenOfLt a z₀ b) ∧
      (¬ ∃ a ∈ Y, ∃ b ∈ Y, betweenOfLt a z₀ b) := by
  have hx : x ∈ X := hconvX hx₁ hx₂ hxx₁ hxx₂
  have hy : y ∈ Y := hconvY hy₁ hy₂ hyy₁ hyy₂
  have hxy_ne : x ≠ y := by rintro rfl; exact hdisj x hx hy
  rcases lt_or_gt_of_ne hxy_ne with hxy | hyx
  · have hlt : ∀ u ∈ X, ∀ v ∈ Y, u < v := by
      intro u hu v hv
      have huy_ne : u ≠ y := by rintro rfl; exact hdisj u hu hy
      have huy : u < y := by
        rcases lt_or_gt_of_ne huy_ne with huy | hyu
        · exact huy
        · exact False.elim (hdisj y (hconvX hx hu hxy hyu) hy)
      have huv_ne : u ≠ v := by rintro rfl; exact hdisj u hu hv
      rcases lt_or_gt_of_ne huv_ne with huv | hvu
      · exact huv
      · exact False.elim (hdisj u hu (hconvY hv hy hvu huy))
    exact exists_cut_point_of_lt hx₁ hx hxx₁ hy₁ hy₂ (hyy₁.trans hyy₂) hlt
  · have hlt : ∀ v ∈ Y, ∀ u ∈ X, v < u := by
      intro v hv u hu
      have hvx_ne : v ≠ x := by rintro rfl; exact hdisj v hx hv
      have hvx : v < x := by
        rcases lt_or_gt_of_ne hvx_ne with hvx | hxv
        · exact hvx
        · exact False.elim (hdisj x hx (hconvY hy hv hyx hxv))
      have hvu_ne : v ≠ u := by rintro rfl; exact hdisj v hu hv
      rcases lt_or_gt_of_ne hvu_ne with hvu | huv
      · exact hvu
      · exact False.elim (hdisj v (hconvX hu hx huv hvx) hv)
    obtain ⟨z₀, ⟨b, hb, a, ha, hba⟩, hnY, hnX⟩ :=
      exists_cut_point_of_lt hy₁ hy hyy₁ hx₁ hx₂ (hxx₁.trans hxx₂) hlt
    exact ⟨z₀, ⟨a, ha, b, hb, betweenOfLt_symm hba⟩, hnX, hnY⟩

/-- Every instance `axDFormula φ ψ` of the modal Dedekind completeness schema `(D)` is valid on
every frame in `CDLBWE` (Lemma 7.13). -/
theorem validOnFrame_axDFormula_of_isCDLBWE {B : W → W → W → Prop} (h : IsCDLBWE B)
    (φ ψ : BhFormula P Ω) : (BhFormula.axDFormula φ ψ).ValidOnFrame B := by
  rw [BhFormula.validOnFrame_iff]
  intro propVal nomVal w
  have : Nonempty W := ⟨w⟩
  have hLBWE : IsLBWE B := h.toIsDLBWE.toIsLBWE
  obtain ⟨_, _, _, _, hB⟩ := exists_linearOrder_of_isCDLBWE h
  rw [BhFormula.axDFormula_def, BhFormula.satisfies_imp]
  simp only [BhFormula.satisfies_and, BhFormula.satisfies_neg,
    BhFormula.satisfies_exAbbr_iff_of_isLBWE hLBWE,
    BhFormula.satisfies_allAbbr_iff_of_isLBWE hLBWE, BhFormula.satisfies_imp,
    BhFormula.satisfies_conv, BhFormula.satisfies_bmod]
  rintro ⟨⟨x, a₁, a₂, ha₁, ha₂, hax⟩, ⟨y, b₁, b₂, hb₁, hb₂, hby⟩, hconvφ, hconvψ, hdisj⟩
  let X : Set W := { u : W | φ.Satisfies B propVal nomVal u }
  let Y : Set W := { u : W | ψ.Satisfies B propVal nomVal u }
  have hX_ord : ∃ x₁ x₂ : W, x₁ ∈ X ∧ x₂ ∈ X ∧ x₁ < x ∧ x < x₂ := by
    rcases (betweenOfLt_iff a₁ x a₂).mp ((hB a₁ x a₂).mpr hax) with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨a₁, a₂, ha₁, ha₂, h1, h2⟩
    · exact ⟨a₂, a₁, ha₂, ha₁, h1, h2⟩
  have hY_ord : ∃ y₁ y₂ : W, y₁ ∈ Y ∧ y₂ ∈ Y ∧ y₁ < y ∧ y < y₂ := by
    rcases (betweenOfLt_iff b₁ y b₂).mp ((hB b₁ y b₂).mpr hby) with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨b₁, b₂, hb₁, hb₂, h1, h2⟩
    · exact ⟨b₂, b₁, hb₂, hb₁, h1, h2⟩
  obtain ⟨x₁, x₂, hx₁, hx₂, hxx₁, hxx₂⟩ := hX_ord
  obtain ⟨y₁, y₂, hy₁, hy₂, hyy₁, hyy₂⟩ := hY_ord
  have hcX : ∀ ⦃a u b : W⦄, a ∈ X → b ∈ X → a < u → u < b → u ∈ X := fun a u b ha hb hau hub ↦
    hconvφ u ⟨a, b, ha, hb, (hB a u b).mp (betweenOfLt_of_lt hau hub)⟩
  have hcY : ∀ ⦃a u b : W⦄, a ∈ Y → b ∈ Y → a < u → u < b → u ∈ Y := fun a u b ha hb hau hub ↦
    hconvψ u ⟨a, b, ha, hb, (hB a u b).mp (betweenOfLt_of_lt hau hub)⟩
  have hdXY : ∀ u : W, u ∈ X → u ∈ Y → False := fun u hu hv ↦ hdisj ⟨u, hu, hv⟩
  obtain ⟨z₀, ⟨a, ha, b, hb, hab⟩, hnX, hnY⟩ :=
    exists_cut_point_of_disjoint_convex hx₁ hx₂ hxx₁ hxx₂ hy₁ hy₂ hyy₁ hyy₂ hcX hcY hdXY
  refine ⟨z₀, ⟨a, b, ha, hb, (hB a z₀ b).mp hab⟩, ?_, ?_⟩
  · rintro ⟨u₁, u₂, hu₁, hu₂, hu⟩
    exact hnX ⟨u₁, hu₁, u₂, hu₂, (hB u₁ z₀ u₂).mpr hu⟩
  · rintro ⟨v₁, v₂, hv₁, hv₂, hv⟩
    exact hnY ⟨v₁, hv₁, v₂, hv₂, (hB v₁ z₀ v₂).mpr hv⟩

/-- The modal Dedekind completeness axiom `axD p q` is valid on every frame in `CDLBWE`
(Lemma 7.13). -/
theorem validOnFrame_axD_of_isCDLBWE {B : W → W → W → Prop} (h : IsCDLBWE B) (p q : P) :
    (BhFormula.axD p q : BhFormula P Ω).ValidOnFrame B := by
  rw [BhFormula.axD_def]
  exact validOnFrame_axDFormula_of_isCDLBWE h (.var p) (.var q)

end SoundnessOfAxD

/-! ### Iterated convexity `C C φ → C φ` on `LBWE` (Lemma 7.17, `lem:CCp->Cp`) -/

section IteratedConvexity

variable {P : Type u} {Ω : Type v} {W : Type w}

/-- The formula `C C φ → C φ` is valid on every frame in `LBWE` (Lemma 7.17, `lem:CCp->Cp`). -/
theorem validOnFrame_conv_conv_imp_conv_of_isLBWE {B : W → W → W → Prop} (h : IsLBWE B)
    (φ : BhFormula P Ω) :
    ((BhFormula.conv (BhFormula.conv φ)).imp (BhFormula.conv φ)).ValidOnFrame B := by
  rw [BhFormula.validOnFrame_iff]
  intro propVal nomVal x
  simp only [BhFormula.satisfies_imp, BhFormula.satisfies_conv]
  rintro ⟨y, z, ⟨y₀, y₁, hy₀, hy₁, hy⟩, ⟨z₀, z₁, hz₀, hz₁, hz⟩, hx⟩
  rcases h.between_of_nested hx hy hz with hB | hB | hB | hB
  · exact ⟨y₀, z₀, hy₀, hz₀, hB⟩
  · exact ⟨y₀, z₁, hy₀, hz₁, hB⟩
  · exact ⟨y₁, z₀, hy₁, hz₀, hB⟩
  · exact ⟨y₁, z₁, hy₁, hz₁, hB⟩

/-- Propositional-variable specialization `C C p → C p` on `LBWE` (Lemma 7.17, `lem:CCp->Cp`). -/
theorem validOnFrame_conv_conv_var_imp_conv_var_of_isLBWE {B : W → W → W → Prop} (h : IsLBWE B)
    (p : P) :
    ((BhFormula.conv (BhFormula.conv (.var p))).imp
      (BhFormula.conv (.var p)) : BhFormula P Ω).ValidOnFrame B :=
  validOnFrame_conv_conv_imp_conv_of_isLBWE h (.var p)

end IteratedConvexity

/-! ### Rational-model locality sets `Λ_x`, `Σ_x`, `Π_x` and soundness w.r.t. a model -/

section RationalLocalityDefs

variable {P : Type u} {Ω : Type v}

/-- Formula `φ` is local at `x : ℝ` in the rational model `(ℚ, betweenOfLt, propVal, nomVal)` if
there exist rationals `a < x < a'` such that every rational in `(a, a')` satisfies `φ`. -/
def IsLocalAt (propVal : P → Set ℚ) (nomVal : Ω → ℚ) (x : ℝ) (φ : BhFormula P Ω) : Prop :=
  ∃ a a' : ℚ, (a : ℝ) < x ∧ x < (a' : ℝ) ∧
    ∀ b : ℚ, a < b → b < a' → φ.Satisfies betweenOfLt propVal nomVal b

lemma isLocalAt_def (propVal : P → Set ℚ) (nomVal : Ω → ℚ) (x : ℝ) (φ : BhFormula P Ω) :
    IsLocalAt propVal nomVal x φ =
      ∃ a a' : ℚ, (a : ℝ) < x ∧ x < (a' : ℝ) ∧
        ∀ b : ℚ, a < b → b < a' → φ.Satisfies betweenOfLt propVal nomVal b := by rfl

@[simp, grind =] theorem isLocalAt_iff (propVal : P → Set ℚ) (nomVal : Ω → ℚ) (x : ℝ)
    (φ : BhFormula P Ω) :
    IsLocalAt propVal nomVal x φ ↔
      ∃ a a' : ℚ, (a : ℝ) < x ∧ x < (a' : ℝ) ∧
        ∀ b : ℚ, a < b → b < a' → φ.Satisfies betweenOfLt propVal nomVal b := by rfl

/-- Symmetric characterization of `IsLocalAt` using unordered `betweenOfLt` on `ℝ` and `ℚ`. -/
theorem isLocalAt_iff_betweenOfLt (propVal : P → Set ℚ) (nomVal : Ω → ℚ) (x : ℝ)
    (φ : BhFormula P Ω) :
    IsLocalAt propVal nomVal x φ ↔
      ∃ a a' : ℚ, betweenOfLt (a : ℝ) x (a' : ℝ) ∧
        ∀ b : ℚ, betweenOfLt a b a' → φ.Satisfies betweenOfLt propVal nomVal b := by
  refine ⟨?_, ?_⟩
  · rintro ⟨a, a', hax, hxa', hsat⟩
    have haa' : a < a' := Rat.cast_lt.mp (hax.trans hxa')
    refine ⟨a, a', betweenOfLt_of_lt hax hxa', fun b hb ↦ ?_⟩
    rcases (betweenOfLt_iff a b a').mp hb with ⟨hab, hba'⟩ | ⟨ha'b, hba⟩
    · exact hsat b hab hba'
    · exact False.elim (lt_asymm haa' (ha'b.trans hba))
  · rintro ⟨a, a', hax, hsat⟩
    rcases (betweenOfLt_iff (a : ℝ) x (a' : ℝ)).mp hax with ⟨hax', hxa'⟩ | ⟨ha'x, hxa⟩
    · exact ⟨a, a', hax', hxa', fun b hab hba' ↦ hsat b (betweenOfLt_of_lt hab hba')⟩
    · exact ⟨a', a, ha'x, hxa, fun b ha'b hba ↦ hsat b (betweenOfLt_of_gt ha'b hba)⟩

/-- Set `Λ_x` of formulas local at `x` in the rational model `(ℚ, betweenOfLt, propVal, nomVal)`. -/
def lambdaSet (propVal : P → Set ℚ) (nomVal : Ω → ℚ) (x : ℝ) : Set (BhFormula P Ω) :=
  { φ : BhFormula P Ω | IsLocalAt propVal nomVal x φ }

lemma lambdaSet_def (propVal : P → Set ℚ) (nomVal : Ω → ℚ) (x : ℝ) :
    lambdaSet propVal nomVal x = { φ : BhFormula P Ω | IsLocalAt propVal nomVal x φ } := by rfl

@[simp, grind =] theorem mem_lambdaSet_iff {propVal : P → Set ℚ} {nomVal : Ω → ℚ} {x : ℝ}
    {φ : BhFormula P Ω} :
    φ ∈ lambdaSet propVal nomVal x ↔ IsLocalAt propVal nomVal x φ := by rfl

/-- Repaired set `Σ_x` of modal formulas `⟨B⟩(φ, ψ)` witnessed by rationals `a` and `a'` on
opposite sides of `x` (`betweenOfLt (a : ℝ) x (a' : ℝ)`). -/
def sigmaSet (propVal : P → Set ℚ) (nomVal : Ω → ℚ) (x : ℝ) : Set (BhFormula P Ω) :=
  { θ : BhFormula P Ω | ∃ φ ψ : BhFormula P Ω, θ = φ.bmod ψ ∧
      ∃ a a' : ℚ, φ.Satisfies betweenOfLt propVal nomVal a ∧
        ψ.Satisfies betweenOfLt propVal nomVal a' ∧ betweenOfLt (a : ℝ) x (a' : ℝ) }

lemma sigmaSet_def (propVal : P → Set ℚ) (nomVal : Ω → ℚ) (x : ℝ) :
    sigmaSet propVal nomVal x =
      { θ : BhFormula P Ω | ∃ φ ψ : BhFormula P Ω, θ = φ.bmod ψ ∧
          ∃ a a' : ℚ, φ.Satisfies betweenOfLt propVal nomVal a ∧
            ψ.Satisfies betweenOfLt propVal nomVal a' ∧ betweenOfLt (a : ℝ) x (a' : ℝ) } := by
  rfl

@[simp, grind =] theorem mem_sigmaSet_iff {propVal : P → Set ℚ} {nomVal : Ω → ℚ} {x : ℝ}
    {θ : BhFormula P Ω} :
    θ ∈ sigmaSet propVal nomVal x ↔
      ∃ φ ψ : BhFormula P Ω, θ = φ.bmod ψ ∧
        ∃ a a' : ℚ, φ.Satisfies betweenOfLt propVal nomVal a ∧
          ψ.Satisfies betweenOfLt propVal nomVal a' ∧ betweenOfLt (a : ℝ) x (a' : ℝ) := by
  rfl

@[simp high, grind =] theorem bmod_mem_sigmaSet_iff {propVal : P → Set ℚ} {nomVal : Ω → ℚ}
    {x : ℝ} {φ ψ : BhFormula P Ω} :
    φ.bmod ψ ∈ sigmaSet propVal nomVal x ↔
      ∃ a a' : ℚ, φ.Satisfies betweenOfLt propVal nomVal a ∧
        ψ.Satisfies betweenOfLt propVal nomVal a' ∧ betweenOfLt (a : ℝ) x (a' : ℝ) := by
  rw [mem_sigmaSet_iff]
  refine ⟨?_, fun h ↦ ⟨φ, ψ, rfl, h⟩⟩
  rintro ⟨φ', ψ', heq, h⟩
  obtain ⟨rfl, rfl⟩ := BhFormula.bmod.injEq φ ψ φ' ψ' ▸ heq
  exact h

/-- Literal ordered set `Σ_x` requiring `(a : ℝ) < x ∧ x < (a' : ℝ)` without outer symmetry. -/
def sigmaSetLiteral (propVal : P → Set ℚ) (nomVal : Ω → ℚ) (x : ℝ) : Set (BhFormula P Ω) :=
  { θ : BhFormula P Ω | ∃ φ ψ : BhFormula P Ω, θ = φ.bmod ψ ∧
      ∃ a a' : ℚ, φ.Satisfies betweenOfLt propVal nomVal a ∧
        ψ.Satisfies betweenOfLt propVal nomVal a' ∧ (a : ℝ) < x ∧ x < (a' : ℝ) }

lemma sigmaSetLiteral_def (propVal : P → Set ℚ) (nomVal : Ω → ℚ) (x : ℝ) :
    sigmaSetLiteral propVal nomVal x =
      { θ : BhFormula P Ω | ∃ φ ψ : BhFormula P Ω, θ = φ.bmod ψ ∧
          ∃ a a' : ℚ, φ.Satisfies betweenOfLt propVal nomVal a ∧
            ψ.Satisfies betweenOfLt propVal nomVal a' ∧ (a : ℝ) < x ∧ x < (a' : ℝ) } := by
  rfl

@[simp, grind =] theorem mem_sigmaSetLiteral_iff {propVal : P → Set ℚ} {nomVal : Ω → ℚ}
    {x : ℝ} {θ : BhFormula P Ω} :
    θ ∈ sigmaSetLiteral propVal nomVal x ↔
      ∃ φ ψ : BhFormula P Ω, θ = φ.bmod ψ ∧
        ∃ a a' : ℚ, φ.Satisfies betweenOfLt propVal nomVal a ∧
          ψ.Satisfies betweenOfLt propVal nomVal a' ∧ (a : ℝ) < x ∧ x < (a' : ℝ) := by
  rfl

@[simp high, grind =] theorem bmod_mem_sigmaSetLiteral_iff {propVal : P → Set ℚ}
    {nomVal : Ω → ℚ} {x : ℝ} {φ ψ : BhFormula P Ω} :
    φ.bmod ψ ∈ sigmaSetLiteral propVal nomVal x ↔
      ∃ a a' : ℚ, φ.Satisfies betweenOfLt propVal nomVal a ∧
        ψ.Satisfies betweenOfLt propVal nomVal a' ∧ (a : ℝ) < x ∧ x < (a' : ℝ) := by
  rw [mem_sigmaSetLiteral_iff]
  refine ⟨?_, fun h ↦ ⟨φ, ψ, rfl, h⟩⟩
  rintro ⟨φ', ψ', heq, h⟩
  obtain ⟨rfl, rfl⟩ := BhFormula.bmod.injEq φ ψ φ' ψ' ▸ heq
  exact h

theorem sigmaSetLiteral_subset_sigmaSet (propVal : P → Set ℚ) (nomVal : Ω → ℚ) (x : ℝ) :
    sigmaSetLiteral propVal nomVal x ⊆ sigmaSet propVal nomVal x := by
  rintro _ ⟨φ, ψ, rfl, a, a', ha, ha', hax, hxa'⟩
  exact ⟨φ, ψ, rfl, a, a', ha, ha', betweenOfLt_of_lt hax hxa'⟩

/-- Set `Π_x` of negated betweenness formulas `¬⟨B⟩(φ, ψ)` with `⟨B⟩(φ, ψ) ∉ Σ_x`. -/
def piSet (propVal : P → Set ℚ) (nomVal : Ω → ℚ) (x : ℝ) : Set (BhFormula P Ω) :=
  { θ : BhFormula P Ω | ∃ φ ψ : BhFormula P Ω,
      θ = (φ.bmod ψ).neg ∧ φ.bmod ψ ∉ sigmaSet propVal nomVal x }

lemma piSet_def (propVal : P → Set ℚ) (nomVal : Ω → ℚ) (x : ℝ) :
    piSet propVal nomVal x =
      { θ : BhFormula P Ω | ∃ φ ψ : BhFormula P Ω,
          θ = (φ.bmod ψ).neg ∧ φ.bmod ψ ∉ sigmaSet propVal nomVal x } := by rfl

@[simp, grind =] theorem mem_piSet_iff {propVal : P → Set ℚ} {nomVal : Ω → ℚ} {x : ℝ}
    {θ : BhFormula P Ω} :
    θ ∈ piSet propVal nomVal x ↔
      ∃ φ ψ : BhFormula P Ω, θ = (φ.bmod ψ).neg ∧ φ.bmod ψ ∉ sigmaSet propVal nomVal x := by
  rfl

@[simp high, grind =] theorem neg_bmod_mem_piSet_iff {propVal : P → Set ℚ} {nomVal : Ω → ℚ}
    {x : ℝ} {φ ψ : BhFormula P Ω} :
    (φ.bmod ψ).neg ∈ piSet propVal nomVal x ↔ φ.bmod ψ ∉ sigmaSet propVal nomVal x := by
  rw [mem_piSet_iff]
  refine ⟨?_, fun h ↦ ⟨φ, ψ, rfl, h⟩⟩
  rintro ⟨φ', ψ', heq, h⟩
  have hbmod : φ.bmod ψ = φ'.bmod ψ' := BhFormula.neg.injEq _ _ ▸ heq
  exact hbmod ▸ h

/-- Soundness of the logic `Bh+` (generated by `axD p₀ q₀`) with respect to a model
`(W, B, propVal, nomVal)`: every theorem of `Bh+` is globally true in the model. -/
def IsSoundWrtModel (p₀ q₀ : P) {W : Type w} (B : W → W → W → Prop)
    (propVal : P → Set W) (nomVal : Ω → W) : Prop :=
  ∀ θ : BhFormula P Ω, BhpProvable p₀ q₀ θ → θ.ValidInModel B propVal nomVal

lemma isSoundWrtModel_def (p₀ q₀ : P) {W : Type w} (B : W → W → W → Prop)
    (propVal : P → Set W) (nomVal : Ω → W) :
    IsSoundWrtModel p₀ q₀ B propVal nomVal =
      ∀ θ : BhFormula P Ω, BhpProvable p₀ q₀ θ → θ.ValidInModel B propVal nomVal := by rfl

@[simp, grind =] theorem isSoundWrtModel_iff (p₀ q₀ : P) {W : Type w} (B : W → W → W → Prop)
    (propVal : P → Set W) (nomVal : Ω → W) :
    IsSoundWrtModel p₀ q₀ B propVal nomVal ↔
      ∀ θ : BhFormula P Ω, BhpProvable p₀ q₀ θ → ∀ w : W, θ.Satisfies B propVal nomVal w := by
  simp [isSoundWrtModel_def, BhFormula.validInModel_iff]

theorem isSoundWrtModel_iff_globalTrue (p₀ q₀ : P) {W : Type w} (B : W → W → W → Prop)
    (propVal : P → Set W) (nomVal : Ω → W) :
    IsSoundWrtModel p₀ q₀ B propVal nomVal ↔
      BhFormula.GlobalTrue B propVal nomVal { θ : BhFormula P Ω | BhpProvable p₀ q₀ θ } := by
  simp [BhFormula.globalTrue_iff]

theorem IsSoundWrtModel.satisfies {p₀ q₀ : P} {W : Type w} {B : W → W → W → Prop}
    {propVal : P → Set W} {nomVal : Ω → W}
    (hsound : IsSoundWrtModel p₀ q₀ B propVal nomVal) {θ : BhFormula P Ω}
    (hd : BhpProvable p₀ q₀ θ) (w : W) :
    θ.Satisfies B propVal nomVal w :=
  (isSoundWrtModel_iff p₀ q₀ B propVal nomVal).mp hsound θ hd w

end RationalLocalityDefs

/-! ### Structural and consistency properties of `Λ_x` and `Σ_x` (Lemma 7.16, `lem:4-properties`) -/

section FourProperties

variable {P : Type u} {Ω : Type v}

/-- Lemma 7.16(i) (`lem:4-properties`): `Σ_x ⊆ Λ_x` for every `x : ℝ`. -/
theorem sigmaSet_subset_lambdaSet (propVal : P → Set ℚ) (nomVal : Ω → ℚ) (x : ℝ) :
    sigmaSet propVal nomVal x ⊆ lambdaSet propVal nomVal x := by
  rintro _ ⟨φ, ψ, rfl, a, a', ha, ha', hax⟩
  rw [mem_lambdaSet_iff, isLocalAt_iff_betweenOfLt]
  exact ⟨a, a', hax, fun b hb ↦ (BhFormula.satisfies_bmod φ ψ).mpr ⟨a, a', ha, ha', hb⟩⟩

/-- Verum `⊤` belongs to `Λ_x` for every `x : ℝ`. -/
theorem top_mem_lambdaSet (propVal : P → Set ℚ) (nomVal : Ω → ℚ) (x : ℝ) :
    (.top : BhFormula P Ω) ∈ lambdaSet propVal nomVal x := by
  obtain ⟨a, _, hax⟩ := exists_rat_btwn (sub_one_lt x)
  obtain ⟨a', hxa', _⟩ := exists_rat_btwn (lt_add_one x)
  exact ⟨a, a', hax, hxa', fun _ _ _ ↦ BhFormula.satisfies_top⟩

/-- Lemma 7.16(ii) (`lem:4-properties`): `Λ_x` is closed under binary conjunction. -/
theorem and_mem_lambdaSet {propVal : P → Set ℚ} {nomVal : Ω → ℚ} {x : ℝ}
    {φ ψ : BhFormula P Ω} (hφ : φ ∈ lambdaSet propVal nomVal x)
    (hψ : ψ ∈ lambdaSet propVal nomVal x) :
    φ.and ψ ∈ lambdaSet propVal nomVal x := by
  obtain ⟨a₁, a'₁, ha₁, ha'₁, hsat₁⟩ := hφ
  obtain ⟨a₂, a'₂, ha₂, ha'₂, hsat₂⟩ := hψ
  refine ⟨max a₁ a₂, min a'₁ a'₂, ?_, ?_, fun b hb₁ hb₂ ↦ ?_⟩
  · rcases max_choice a₁ a₂ with h | h <;> simp only [h, ha₁, ha₂]
  · rcases min_choice a'₁ a'₂ with h | h <;> simp only [h, ha'₁, ha'₂]
  · exact (BhFormula.satisfies_and φ ψ).mpr
      ⟨hsat₁ b (lt_of_le_of_lt (le_max_left _ _) hb₁) (lt_of_lt_of_le hb₂ (min_le_left _ _)),
       hsat₂ b (lt_of_le_of_lt (le_max_right _ _) hb₁) (lt_of_lt_of_le hb₂ (min_le_right _ _))⟩

/-- `Λ_x` is closed under finite list conjunctions `conjList`. -/
theorem conjList_mem_lambdaSet {propVal : P → Set ℚ} {nomVal : Ω → ℚ} {x : ℝ}
    {l : List (BhFormula P Ω)} (hl : ∀ ψ ∈ l, ψ ∈ lambdaSet propVal nomVal x) :
    BhFormula.conjList l ∈ lambdaSet propVal nomVal x := by
  induction l with
  | nil =>
    rw [BhFormula.conjList_nil]
    exact top_mem_lambdaSet propVal nomVal x
  | cons ψ tl ih =>
    rw [BhFormula.conjList_cons]
    exact and_mem_lambdaSet (hl ψ List.mem_cons_self)
      (ih fun χ hχ ↦ hl χ (List.mem_cons_of_mem ψ hχ))

/-- Lemma 7.16(iii) (`lem:4-properties`): for every nominal `i` and irrational `x`, `¬ i ∈ Λ_x`. -/
theorem neg_nom_mem_lambdaSet (propVal : P → Set ℚ) (nomVal : Ω → ℚ) {x : ℝ}
    (hx : Irrational x) (i : Ω) :
    (BhFormula.nom i : BhFormula P Ω).neg ∈ lambdaSet propVal nomVal x := by
  rcases lt_or_gt_of_ne (hx.ne_rat (nomVal i)) with hlt | hgt
  · obtain ⟨a, _, hax⟩ := exists_rat_btwn (sub_one_lt x)
    exact ⟨a, nomVal i, hax, hlt, fun b _ hb ↦ by simp [hb.ne]⟩
  · obtain ⟨a', hxa', _⟩ := exists_rat_btwn (lt_add_one x)
    exact ⟨nomVal i, a', hgt, hxa', fun b hb _ ↦ by simp [hb.ne']⟩

/-- Lemma 7.16(iv), first claim (`lem:4-properties`): if `Bh+` is sound w.r.t. the rational model,
then no formula in `Λ_x` refutes `⊤` (`⊬_{Bh+} φ → ⊥`). -/
theorem not_bhpProvable_imp_bot_of_mem_lambdaSet {p₀ q₀ : P} {propVal : P → Set ℚ}
    {nomVal : Ω → ℚ}
    (hsound : IsSoundWrtModel p₀ q₀ (betweenOfLt : ℚ → ℚ → ℚ → Prop) propVal nomVal)
    (x : ℝ) {φ : BhFormula P Ω} (hφ : φ ∈ lambdaSet propVal nomVal x) :
    ¬ BhpProvable p₀ q₀ (φ.imp .bot) := by
  intro hd
  obtain ⟨a, a', hax, hxa', hsat⟩ := hφ
  obtain ⟨b, hab, hbx⟩ := exists_rat_btwn hax
  have hab' : a < b := Rat.cast_lt.mp hab
  have hba' : b < a' := Rat.cast_lt.mp (hbx.trans hxa')
  have himp := hsound.satisfies hd b
  simp only [BhFormula.satisfies_imp, BhFormula.satisfies_bot] at himp
  exact himp (hsat b hab' hba')

/-- Lemma 7.16(iv), second claim (`lem:4-properties`): if `Bh+` is sound w.r.t. the rational model,
then `Λ_x` is `Bh+`-consistent for every `x : ℝ`. -/
theorem consistent_lambdaSet {p₀ q₀ : P} {propVal : P → Set ℚ} {nomVal : Ω → ℚ}
    (hsound : IsSoundWrtModel p₀ q₀ (betweenOfLt : ℚ → ℚ → ℚ → Prop) propVal nomVal)
    (x : ℝ) :
    Consistent (BhpAx p₀ q₀) (lambdaSet propVal nomVal x) := by
  rw [consistent_iff, setDerives_iff]
  rintro ⟨l, hl, hder⟩
  exact not_bhpProvable_imp_bot_of_mem_lambdaSet hsound x (conjList_mem_lambdaSet hl)
    ((bhpProvable_iff p₀ q₀ _).mpr hder)

end FourProperties

/-! ### Finite disjunction lemma at irrational cuts (Lemma 7.18) and Corollary 7.19 -/

section CompletenessForRealsLemmas

variable {P : Type u} {Ω : Type v}

private lemma left_witness_bound {propVal : P → Set ℚ} {nomVal : Ω → ℚ} {x : ℝ}
    (hx : Irrational x) {φ ψ : BhFormula P Ω}
    (hnot : φ.bmod ψ ∉ sigmaSet propVal nomVal x) {a a₁ a₂ : ℚ}
    (hax : (a : ℝ) < x) (ha₁ : φ.Satisfies betweenOfLt propVal nomVal a₁)
    (ha₂ : ψ.Satisfies betweenOfLt propVal nomVal a₂) (hba : betweenOfLt a₁ a a₂) :
    (a₁ : ℝ) < x ∧ (a₂ : ℝ) < x ∧
      ∀ b : ℚ, (φ.or ψ).Satisfies betweenOfLt propVal nomVal b → (b : ℝ) < x := by
  have ha₁₂ : (a₁ : ℝ) < x ∧ (a₂ : ℝ) < x := by
    rcases (betweenOfLt_iff a₁ a a₂).mp hba with ⟨h1, _⟩ | ⟨h2, _⟩
    · have ha₁x : (a₁ : ℝ) < x := (Rat.cast_lt.mpr h1).trans hax
      rcases lt_or_gt_of_ne (hx.ne_rat a₂).symm with ha₂x | hxa₂
      · exact ⟨ha₁x, ha₂x⟩
      · exact False.elim (hnot (bmod_mem_sigmaSet_iff.mpr
          ⟨a₁, a₂, ha₁, ha₂, betweenOfLt_of_lt ha₁x hxa₂⟩))
    · have ha₂x : (a₂ : ℝ) < x := (Rat.cast_lt.mpr h2).trans hax
      rcases lt_or_gt_of_ne (hx.ne_rat a₁).symm with ha₁x | hxa₁
      · exact ⟨ha₁x, ha₂x⟩
      · exact False.elim (hnot (bmod_mem_sigmaSet_iff.mpr
          ⟨a₁, a₂, ha₁, ha₂, betweenOfLt_of_gt ha₂x hxa₁⟩))
  refine ⟨ha₁₂.1, ha₁₂.2, fun b hb ↦ ?_⟩
  rcases lt_or_gt_of_ne (hx.ne_rat b).symm with hbx | hxb
  · exact hbx
  · exfalso
    rcases (BhFormula.satisfies_or φ ψ).mp hb with hbφ | hbψ
    · exact hnot (bmod_mem_sigmaSet_iff.mpr ⟨b, a₂, hbφ, ha₂, betweenOfLt_of_gt ha₁₂.2 hxb⟩)
    · exact hnot (bmod_mem_sigmaSet_iff.mpr ⟨a₁, b, ha₁, hbψ, betweenOfLt_of_lt ha₁₂.1 hxb⟩)

private lemma right_witness_bound {propVal : P → Set ℚ} {nomVal : Ω → ℚ} {x : ℝ}
    (hx : Irrational x) {φ ψ : BhFormula P Ω}
    (hnot : φ.bmod ψ ∉ sigmaSet propVal nomVal x) {a' a'₁ a'₂ : ℚ}
    (hxa' : x < (a' : ℝ)) (ha'₁ : φ.Satisfies betweenOfLt propVal nomVal a'₁)
    (ha'₂ : ψ.Satisfies betweenOfLt propVal nomVal a'₂) (hba' : betweenOfLt a'₁ a' a'₂) :
    x < (a'₁ : ℝ) ∧ x < (a'₂ : ℝ) ∧
      ∀ c : ℚ, (φ.or ψ).Satisfies betweenOfLt propVal nomVal c → x < (c : ℝ) := by
  have ha'₁₂ : x < (a'₁ : ℝ) ∧ x < (a'₂ : ℝ) := by
    rcases (betweenOfLt_iff a'₁ a' a'₂).mp hba' with ⟨_, h2⟩ | ⟨_, h1⟩
    · have hxa'₂ : x < (a'₂ : ℝ) := hxa'.trans (Rat.cast_lt.mpr h2)
      rcases lt_or_gt_of_ne (hx.ne_rat a'₁) with hxa'₁ | ha'₁x
      · exact ⟨hxa'₁, hxa'₂⟩
      · exact False.elim (hnot (bmod_mem_sigmaSet_iff.mpr
          ⟨a'₁, a'₂, ha'₁, ha'₂, betweenOfLt_of_lt ha'₁x hxa'₂⟩))
    · have hxa'₁ : x < (a'₁ : ℝ) := hxa'.trans (Rat.cast_lt.mpr h1)
      rcases lt_or_gt_of_ne (hx.ne_rat a'₂) with hxa'₂ | ha'₂x
      · exact ⟨hxa'₁, hxa'₂⟩
      · exact False.elim (hnot (bmod_mem_sigmaSet_iff.mpr
          ⟨a'₁, a'₂, ha'₁, ha'₂, betweenOfLt_of_gt ha'₂x hxa'₁⟩))
  refine ⟨ha'₁₂.1, ha'₁₂.2, fun c hc ↦ ?_⟩
  rcases lt_or_gt_of_ne (hx.ne_rat c) with hxc | hcx
  · exact hxc
  · exfalso
    rcases (BhFormula.satisfies_or φ ψ).mp hc with hcφ | hcψ
    · exact hnot (bmod_mem_sigmaSet_iff.mpr ⟨c, a'₂, hcφ, ha'₂, betweenOfLt_of_lt hcx ha'₁₂.2⟩)
    · exact hnot (bmod_mem_sigmaSet_iff.mpr ⟨a'₁, c, ha'₁, hcψ, betweenOfLt_of_gt hcx ha'₁₂.1⟩)

private lemma exists_lt_of_csInf_lt_real {U : Set ℝ} (hU : U.Nonempty) {r : ℝ}
    (hr : sInf U < r) : ∃ u ∈ U, u < r := by
  by_contra! hge
  exact not_lt_of_ge (le_csInf hU hge) hr

private lemma contradiction_of_csSup_eq_csInf {p₀ q₀ : P} (hpq : p₀ ≠ q₀)
    {propVal : P → Set ℚ} {nomVal : Ω → ℚ}
    (hsound : IsSoundWrtModel p₀ q₀ (betweenOfLt : ℚ → ℚ → ℚ → Prop) propVal nomVal)
    {x : ℝ} (hx : Irrational x) {χ₁ χ₂ : BhFormula P Ω}
    (hL_lt : ∀ b : ℚ, χ₁.Satisfies betweenOfLt propVal nomVal b → (b : ℝ) < x)
    (hL_ne :
      ({ r : ℝ | ∃ b : ℚ, χ₁.Satisfies betweenOfLt propVal nomVal b ∧ (b : ℝ) = r }).Nonempty)
    (hsSup :
      sSup { r : ℝ | ∃ b : ℚ, χ₁.Satisfies betweenOfLt propVal nomVal b ∧ (b : ℝ) = r } = x)
    (hU_gt : ∀ c : ℚ, χ₂.Satisfies betweenOfLt propVal nomVal c → x < (c : ℝ))
    (hU_ne :
      ({ r : ℝ | ∃ c : ℚ, χ₂.Satisfies betweenOfLt propVal nomVal c ∧ (c : ℝ) = r }).Nonempty)
    (hsInf :
      sInf { r : ℝ | ∃ c : ℚ, χ₂.Satisfies betweenOfLt propVal nomVal c ∧ (c : ℝ) = r } = x) :
    False := by
  have hLBWE : IsLBWE (betweenOfLt : ℚ → ℚ → ℚ → Prop) := isLBWE_betweenOfLt
  let α : BhFormula P Ω := BhFormula.conv χ₁
  let β : BhFormula P Ω := BhFormula.conv χ₂
  have hα_lt : ∀ q : ℚ, α.Satisfies betweenOfLt propVal nomVal q → (q : ℝ) < x := by
    intro q hq
    obtain ⟨b₁, b₂, hb₁, hb₂, hbq⟩ := (BhFormula.satisfies_conv χ₁).mp hq
    rcases (betweenOfLt_iff b₁ q b₂).mp hbq with ⟨_, hqb₂⟩ | ⟨_, hqb₁⟩
    · exact (Rat.cast_lt.mpr hqb₂).trans (hL_lt b₂ hb₂)
    · exact (Rat.cast_lt.mpr hqb₁).trans (hL_lt b₁ hb₁)
  have hβ_gt : ∀ q : ℚ, β.Satisfies betweenOfLt propVal nomVal q → x < (q : ℝ) := by
    intro q hq
    obtain ⟨c₁, c₂, hc₁, hc₂, hcq⟩ := (BhFormula.satisfies_conv χ₂).mp hq
    rcases (betweenOfLt_iff c₁ q c₂).mp hcq with ⟨hc₁q, _⟩ | ⟨hc₂q, _⟩
    · exact (hU_gt c₁ hc₁).trans (Rat.cast_lt.mpr hc₁q)
    · exact (hU_gt c₂ hc₂).trans (Rat.cast_lt.mpr hc₂q)
  have hex_α_gt : ∀ r : ℝ, r < x →
      ∃ q : ℚ, r < (q : ℝ) ∧ α.Satisfies betweenOfLt propVal nomVal q := by
    intro r hr
    obtain ⟨_, ⟨b₁, hb₁, rfl⟩, hrb₁⟩ := exists_lt_of_lt_csSup hL_ne (hsSup.symm ▸ hr)
    obtain ⟨_, ⟨b₂, hb₂, rfl⟩, hb₁b₂⟩ :=
      exists_lt_of_lt_csSup hL_ne (hsSup.symm ▸ hL_lt b₁ hb₁)
    obtain ⟨q, hb₁q, hqb₂⟩ := exists_between (Rat.cast_lt.mp hb₁b₂)
    exact ⟨q, hrb₁.trans (Rat.cast_lt.mpr hb₁q),
      (BhFormula.satisfies_conv χ₁).mpr ⟨b₁, b₂, hb₁, hb₂, betweenOfLt_of_lt hb₁q hqb₂⟩⟩
  have hex_β_lt : ∀ r : ℝ, x < r →
      ∃ q : ℚ, (q : ℝ) < r ∧ β.Satisfies betweenOfLt propVal nomVal q := by
    intro r hr
    obtain ⟨_, ⟨c₁, hc₁, rfl⟩, hc₁r⟩ := exists_lt_of_csInf_lt_real hU_ne (hsInf.symm ▸ hr)
    obtain ⟨_, ⟨c₂, hc₂, rfl⟩, hc₂c₁⟩ :=
      exists_lt_of_csInf_lt_real hU_ne (hsInf.symm ▸ hU_gt c₁ hc₁)
    obtain ⟨q, hc₂q, hqc₁⟩ := exists_between (Rat.cast_lt.mp hc₂c₁)
    exact ⟨q, (Rat.cast_lt.mpr hqc₁).trans hc₁r,
      (BhFormula.satisfies_conv χ₂).mpr ⟨c₂, c₁, hc₂, hc₁, betweenOfLt_of_lt hc₂q hqc₁⟩⟩
  have hex_conv_α : ∃ q : ℚ, (BhFormula.conv α).Satisfies betweenOfLt propVal nomVal q := by
    obtain ⟨q₁, _, hq₁⟩ := hex_α_gt (x - 1) (sub_one_lt x)
    obtain ⟨q₂, hq₁₂, hq₂⟩ := hex_α_gt (q₁ : ℝ) (hα_lt q₁ hq₁)
    obtain ⟨q, h1, h2⟩ := exists_between (Rat.cast_lt.mp hq₁₂)
    exact ⟨q, (BhFormula.satisfies_conv α).mpr ⟨q₁, q₂, hq₁, hq₂, betweenOfLt_of_lt h1 h2⟩⟩
  have hex_conv_β : ∃ q : ℚ, (BhFormula.conv β).Satisfies betweenOfLt propVal nomVal q := by
    obtain ⟨q₁, _, hq₁⟩ := hex_β_lt (x + 1) (lt_add_one x)
    obtain ⟨q₂, hq₂₁, hq₂⟩ := hex_β_lt (q₁ : ℝ) (hβ_gt q₁ hq₁)
    obtain ⟨q, h1, h2⟩ := exists_between (Rat.cast_lt.mp hq₂₁)
    exact ⟨q, (BhFormula.satisfies_conv β).mpr ⟨q₂, q₁, hq₂, hq₁, betweenOfLt_of_lt h1 h2⟩⟩
  have haxD := hsound.satisfies (bhDerives_axDFormula hpq α β) 0
  rw [BhFormula.axDFormula_def, BhFormula.satisfies_imp] at haxD
  simp only [BhFormula.satisfies_and, BhFormula.satisfies_neg,
    BhFormula.satisfies_exAbbr_iff_of_isLBWE hLBWE,
    BhFormula.satisfies_allAbbr_iff_of_isLBWE hLBWE] at haxD
  have hvalidα := validOnFrame_conv_conv_imp_conv_of_isLBWE (P := P) (Ω := Ω) hLBWE χ₁
  have hvalidβ := validOnFrame_conv_conv_imp_conv_of_isLBWE (P := P) (Ω := Ω) hLBWE χ₂
  rw [BhFormula.validOnFrame_iff] at hvalidα hvalidβ
  have hcons := haxD ⟨hex_conv_α, hex_conv_β,
    fun u ↦ hvalidα propVal nomVal u,
    fun u ↦ hvalidβ propVal nomVal u,
    fun ⟨u, huα, huβ⟩ ↦ lt_asymm (hα_lt u huα) (hβ_gt u huβ)⟩
  obtain ⟨aStar, hbmodStar, hnα, hnβ⟩ := hcons
  obtain ⟨u₁, u₂, hu₁, hu₂, hbu⟩ := (BhFormula.satisfies_bmod α β).mp hbmodStar
  have hu₁₂ : u₁ < u₂ := Rat.cast_lt.mp ((hα_lt u₁ hu₁).trans (hβ_gt u₂ hu₂))
  have hu_ord : u₁ < aStar ∧ aStar < u₂ := by
    rcases (betweenOfLt_iff u₁ aStar u₂).mp hbu with h1 | ⟨h2, h1⟩
    · exact h1
    · exact False.elim (lt_asymm hu₁₂ (h2.trans h1))
  rcases lt_or_gt_of_ne (hx.ne_rat aStar).symm with haStar_lt | haStar_gt
  · obtain ⟨q₃, haStar_q₃, hq₃⟩ := hex_α_gt (aStar : ℝ) haStar_lt
    exact hnα ((BhFormula.satisfies_conv α).mpr
      ⟨u₁, q₃, hu₁, hq₃, betweenOfLt_of_lt hu_ord.1 (Rat.cast_lt.mp haStar_q₃)⟩)
  · obtain ⟨q'₃, hq'₃_aStar, hq'₃⟩ := hex_β_lt (aStar : ℝ) haStar_gt
    exact hnβ ((BhFormula.satisfies_conv β).mpr
      ⟨q'₃, u₂, hq'₃, hu₂, betweenOfLt_of_lt (Rat.cast_lt.mp hq'₃_aStar) hu_ord.2⟩)

/-- Lemma 7.18 (`lem:for-completeness-of-R`): in any rational model `(ℚ, betweenOfLt)` with respect
to which `Bh+` (`p₀ ≠ q₀`) is sound, if a finite disjunction of betweenness formulas `⟨B⟩(φ_i, ψ_i)`
is local at an irrational `x`, then at least one disjunct belongs to `Σ_x`. -/
theorem exists_mem_sigmaSet_of_disjBmod_local {p₀ q₀ : P} (hpq : p₀ ≠ q₀)
    {propVal : P → Set ℚ} {nomVal : Ω → ℚ}
    (hsound : IsSoundWrtModel p₀ q₀ (betweenOfLt : ℚ → ℚ → ℚ → Prop) propVal nomVal)
    {x : ℝ} (hx : Irrational x) (pairs : List (BhFormula P Ω × BhFormula P Ω))
    (hloc : IsLocalAt propVal nomVal x (BhFormula.disjList (pairs.map fun p ↦ p.1.bmod p.2))) :
    ∃ p ∈ pairs, p.1.bmod p.2 ∈ sigmaSet propVal nomVal x := by
  classical
  suffices hmain : ∀ n : ℕ, ∀ pairs : List (BhFormula P Ω × BhFormula P Ω), pairs.length ≤ n →
      IsLocalAt propVal nomVal x (BhFormula.disjList (pairs.map fun p ↦ p.1.bmod p.2)) →
      ∃ p ∈ pairs, p.1.bmod p.2 ∈ sigmaSet propVal nomVal x from
    hmain pairs.length pairs le_rfl hloc
  intro n
  induction n with
  | zero =>
    intro pairs hlen hloc'
    obtain ⟨a₀, a'₀, ha₀, ha'₀, hsat₀⟩ := hloc'
    obtain ⟨a, ha₀a, hax⟩ := exists_rat_btwn ha₀
    have ha_mem := hsat₀ a (Rat.cast_lt.mp ha₀a) (Rat.cast_lt.mp (hax.trans ha'₀))
    rw [List.eq_nil_of_length_eq_zero (Nat.le_zero.mp hlen)] at ha_mem
    simp at ha_mem
  | succ n ih =>
    intro pairs hlen hloc'
    obtain ⟨a₀, a'₀, ha₀, ha'₀, hsat₀⟩ := hloc'
    obtain ⟨a, ha₀a, hax⟩ := exists_rat_btwn ha₀
    obtain ⟨a', hxa', ha'a'₀⟩ := exists_rat_btwn ha'₀
    have ha_sat := hsat₀ a (Rat.cast_lt.mp ha₀a) (Rat.cast_lt.mp (hax.trans ha'₀))
    rw [BhFormula.satisfies_disjList_iff] at ha_sat
    obtain ⟨_, hp₁_map, ha_bmod⟩ := ha_sat
    obtain ⟨p₁, hp₁, rfl⟩ := List.mem_map.mp hp₁_map
    by_cases hmem₁ : p₁.1.bmod p₁.2 ∈ sigmaSet propVal nomVal x
    · exact ⟨p₁, hp₁, hmem₁⟩
    obtain ⟨a₁, a₂, ha₁, ha₂, hba⟩ := (BhFormula.satisfies_bmod p₁.1 p₁.2).mp ha_bmod
    obtain ⟨ha₁x, _, hL_lt⟩ := left_witness_bound hx hmem₁ hax ha₁ ha₂ hba
    let L : Set ℝ :=
      { r : ℝ | ∃ b : ℚ, (p₁.1.or p₁.2).Satisfies betweenOfLt propVal nomVal b ∧ (b : ℝ) = r }
    have hL_ne : L.Nonempty := ⟨(a₁ : ℝ), a₁, (BhFormula.satisfies_or _ _).mpr (Or.inl ha₁), rfl⟩
    have hL_ub : ∀ r ∈ L, r ≤ x := by rintro _ ⟨b, hb, rfl⟩; exact (hL_lt b hb).le
    have hL_bdd : BddAbove L := ⟨x, hL_ub⟩
    have hs_le : sSup L ≤ x := csSup_le hL_ne hL_ub
    rcases lt_or_eq_of_le hs_le with hs_lt | hs_eq
    · obtain ⟨a_s, hsa_s, ha_sx⟩ := exists_rat_btwn hs_lt
      let pairs' := pairs.filter (fun p ↦ decide (p ≠ p₁))
      have hlen' : pairs'.length ≤ n := by
        have hlt_len : pairs'.length < pairs.length :=
          List.length_filter_lt_length_iff_exists.mpr ⟨p₁, hp₁, by simp⟩
        omega
      have hloc_sub : IsLocalAt propVal nomVal x
          (BhFormula.disjList (pairs'.map fun p ↦ p.1.bmod p.2)) := by
        refine ⟨max a₀ a_s, a'₀, ?_, ha'₀, fun q hq₁ hq₂ ↦ ?_⟩
        · rcases max_choice a₀ a_s with h | h <;> simp only [h, ha₀, ha_sx]
        · have ha₀q : a₀ < q := lt_of_le_of_lt (le_max_left _ _) hq₁
          have ha_sq : a_s < q := lt_of_le_of_lt (le_max_right _ _) hq₁
          have hq_sat := (BhFormula.satisfies_disjList_iff _).mp (hsat₀ q ha₀q hq₂)
          obtain ⟨_, hp_map, hq_p⟩ := hq_sat
          obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hp_map
          have hne_p : p ≠ p₁ := by
            rintro rfl
            obtain ⟨c₁, c₂, hc₁, hc₂, hbc⟩ := (BhFormula.satisfies_bmod p.1 p.2).mp hq_p
            have hc₁_lt : c₁ < q := Rat.cast_lt.mp <|
              lt_of_le_of_lt (le_csSup hL_bdd
                ⟨c₁, (BhFormula.satisfies_or _ _).mpr (Or.inl hc₁), rfl⟩)
                (hsa_s.trans (Rat.cast_lt.mpr ha_sq))
            have hc₂_lt : c₂ < q := Rat.cast_lt.mp <|
              lt_of_le_of_lt (le_csSup hL_bdd
                ⟨c₂, (BhFormula.satisfies_or _ _).mpr (Or.inr hc₂), rfl⟩)
                (hsa_s.trans (Rat.cast_lt.mpr ha_sq))
            rcases (betweenOfLt_iff c₁ q c₂).mp hbc with ⟨_, hqc₂⟩ | ⟨_, hqc₁⟩
            · exact lt_asymm hc₂_lt hqc₂
            · exact lt_asymm hc₁_lt hqc₁
          rw [BhFormula.satisfies_disjList_iff]
          exact ⟨p.1.bmod p.2,
            List.mem_map.mpr ⟨p, List.mem_filter.mpr ⟨hp, decide_eq_true hne_p⟩, rfl⟩, hq_p⟩
      obtain ⟨p, hp', hmem⟩ := ih pairs' hlen' hloc_sub
      exact ⟨p, List.mem_of_mem_filter hp', hmem⟩
    · have ha'_sat := hsat₀ a' (Rat.cast_lt.mp (ha₀.trans hxa')) (Rat.cast_lt.mp ha'a'₀)
      rw [BhFormula.satisfies_disjList_iff] at ha'_sat
      obtain ⟨_, hp₂_map, ha'_bmod⟩ := ha'_sat
      obtain ⟨p₂, hp₂, rfl⟩ := List.mem_map.mp hp₂_map
      by_cases hmem₂ : p₂.1.bmod p₂.2 ∈ sigmaSet propVal nomVal x
      · exact ⟨p₂, hp₂, hmem₂⟩
      obtain ⟨a'₁, a'₂, ha'₁, ha'₂, hba'⟩ := (BhFormula.satisfies_bmod p₂.1 p₂.2).mp ha'_bmod
      obtain ⟨hxa'₁, _, hU_gt⟩ := right_witness_bound hx hmem₂ hxa' ha'₁ ha'₂ hba'
      let U : Set ℝ :=
        { r : ℝ | ∃ c : ℚ, (p₂.1.or p₂.2).Satisfies betweenOfLt propVal nomVal c ∧ (c : ℝ) = r }
      have hU_ne : U.Nonempty :=
        ⟨(a'₁ : ℝ), a'₁, (BhFormula.satisfies_or _ _).mpr (Or.inl ha'₁), rfl⟩
      have hU_lb : ∀ r ∈ U, x ≤ r := by rintro _ ⟨c, hc, rfl⟩; exact (hU_gt c hc).le
      have hU_bdd : BddBelow U := ⟨x, hU_lb⟩
      have ht_ge : x ≤ sInf U := le_csInf hU_ne hU_lb
      rcases lt_or_eq_of_le ht_ge with ht_gt | ht_eq
      · obtain ⟨a'_t, hxa'_t, ha'_tt⟩ := exists_rat_btwn ht_gt
        let pairs' := pairs.filter (fun p ↦ decide (p ≠ p₂))
        have hlen' : pairs'.length ≤ n := by
          have hlt_len : pairs'.length < pairs.length :=
            List.length_filter_lt_length_iff_exists.mpr ⟨p₂, hp₂, by simp⟩
          omega
        have hloc_sub : IsLocalAt propVal nomVal x
            (BhFormula.disjList (pairs'.map fun p ↦ p.1.bmod p.2)) := by
          refine ⟨a₀, min a'₀ a'_t, ha₀, ?_, fun q hq₁ hq₂ ↦ ?_⟩
          · rcases min_choice a'₀ a'_t with h | h <;> simp only [h, ha'₀, hxa'_t]
          · have hqa'₀ : q < a'₀ := lt_of_lt_of_le hq₂ (min_le_left _ _)
            have hqa'_t : q < a'_t := lt_of_lt_of_le hq₂ (min_le_right _ _)
            have hq_sat := (BhFormula.satisfies_disjList_iff _).mp (hsat₀ q hq₁ hqa'₀)
            obtain ⟨_, hp_map, hq_p⟩ := hq_sat
            obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hp_map
            have hne_p : p ≠ p₂ := by
              rintro rfl
              obtain ⟨d₁, d₂, hd₁, hd₂, hbd⟩ := (BhFormula.satisfies_bmod p.1 p.2).mp hq_p
              have hq_lt₁ : q < d₁ := Rat.cast_lt.mp <|
                lt_of_lt_of_le ((Rat.cast_lt.mpr hqa'_t).trans ha'_tt)
                  (csInf_le hU_bdd ⟨d₁, (BhFormula.satisfies_or _ _).mpr (Or.inl hd₁), rfl⟩)
              have hq_lt₂ : q < d₂ := Rat.cast_lt.mp <|
                lt_of_lt_of_le ((Rat.cast_lt.mpr hqa'_t).trans ha'_tt)
                  (csInf_le hU_bdd ⟨d₂, (BhFormula.satisfies_or _ _).mpr (Or.inr hd₂), rfl⟩)
              rcases (betweenOfLt_iff d₁ q d₂).mp hbd with ⟨hd₁q, _⟩ | ⟨hd₂q, _⟩
              · exact lt_asymm hq_lt₁ hd₁q
              · exact lt_asymm hq_lt₂ hd₂q
            rw [BhFormula.satisfies_disjList_iff]
            exact ⟨p.1.bmod p.2,
              List.mem_map.mpr ⟨p, List.mem_filter.mpr ⟨hp, decide_eq_true hne_p⟩, rfl⟩, hq_p⟩
        obtain ⟨p, hp', hmem⟩ := ih pairs' hlen' hloc_sub
        exact ⟨p, List.mem_of_mem_filter hp', hmem⟩
      · exact False.elim (contradiction_of_csSup_eq_csInf hpq hsound hx
          hL_lt hL_ne hs_eq hU_gt hU_ne ht_eq.symm)

/-- Corollary 7.19, first claim: if `Bh+` (`p₀ ≠ q₀`) is sound w.r.t. `(ℚ, betweenOfLt)` and `x`
is irrational, then no `φ ∈ Λ_x` and finite family of negated betweenness formulas in `Π_x`
satisfy `⊢_{Bh+} φ → ⋁_i ⟨B⟩(φ_i, ψ_i)`. -/
theorem not_bhpProvable_imp_disjBmod {p₀ q₀ : P} (hpq : p₀ ≠ q₀)
    {propVal : P → Set ℚ} {nomVal : Ω → ℚ}
    (hsound : IsSoundWrtModel p₀ q₀ (betweenOfLt : ℚ → ℚ → ℚ → Prop) propVal nomVal)
    {x : ℝ} (hx : Irrational x) {φ : BhFormula P Ω}
    (hφ : φ ∈ lambdaSet propVal nomVal x)
    (pairs : List (BhFormula P Ω × BhFormula P Ω))
    (hpairs : ∀ p ∈ pairs, (p.1.bmod p.2).neg ∈ piSet propVal nomVal x) :
    ¬ BhpProvable p₀ q₀ (φ.imp (BhFormula.disjList (pairs.map fun p ↦ p.1.bmod p.2))) := by
  intro hd
  obtain ⟨a, a', hax, hxa', hsat⟩ := hφ
  have hloc : IsLocalAt propVal nomVal x
      (BhFormula.disjList (pairs.map fun p ↦ p.1.bmod p.2)) := by
    refine ⟨a, a', hax, hxa', fun b hab hba' ↦ ?_⟩
    exact (BhFormula.satisfies_imp _ _).mp (hsound.satisfies hd b) (hsat b hab hba')
  obtain ⟨p, hp, hmem⟩ := exists_mem_sigmaSet_of_disjBmod_local hpq hsound hx pairs hloc
  exact (neg_bmod_mem_piSet_iff.mp (hpairs p hp)) hmem

private lemma split_lambda_pi_list {propVal : P → Set ℚ} {nomVal : Ω → ℚ} {x : ℝ}
    (l : List (BhFormula P Ω))
    (hl : ∀ ψ ∈ l, ψ ∈ lambdaSet propVal nomVal x ∪ piSet propVal nomVal x) :
    ∃ (lΛ : List (BhFormula P Ω)) (pairs : List (BhFormula P Ω × BhFormula P Ω)),
      (∀ ψ ∈ lΛ, ψ ∈ lambdaSet propVal nomVal x) ∧
      (∀ p ∈ pairs, (p.1.bmod p.2).neg ∈ piSet propVal nomVal x) ∧
      (((BhFormula.conjList l).imp .bot).imp
        ((BhFormula.conjList lΛ).imp
          (BhFormula.disjList (pairs.map fun p ↦ p.1.bmod p.2)))).IsPropositionalTautology := by
  induction l with
  | nil =>
    refine ⟨[], [], fun _ h ↦ False.elim (List.not_mem_nil h),
      fun _ h ↦ False.elim (List.not_mem_nil h), ?_⟩
    rw [BhFormula.isPropositionalTautology_iff]
    intro v
    simp
  | cons χ tl ih =>
    obtain ⟨lΛ, pairs, hlΛ, hpairs, htaut⟩ :=
      ih fun ψ hψ ↦ hl ψ (List.mem_cons_of_mem χ hψ)
    rw [BhFormula.isPropositionalTautology_iff] at htaut
    rcases hl χ List.mem_cons_self with hχΛ | hχPi
    · refine ⟨χ :: lΛ, pairs,
        fun ψ hψ ↦ (List.mem_cons.mp hψ).elim (fun e ↦ e ▸ hχΛ) (hlΛ ψ), hpairs, ?_⟩
      rw [BhFormula.isPropositionalTautology_iff]
      intro v
      have htv := htaut v
      simp only [BhFormula.conjList_cons, BhFormula.propEval_imp, BhFormula.propEval_and,
        BhFormula.propEval_bot] at htv ⊢
      exact fun hbot ⟨hχ, hcl⟩ ↦ htv (fun htl ↦ hbot ⟨hχ, htl⟩) hcl
    · obtain ⟨φ₁, ψ₁, rfl, hnot⟩ := mem_piSet_iff.mp hχPi
      refine ⟨lΛ, (φ₁, ψ₁) :: pairs, hlΛ,
        fun p hp ↦ (List.mem_cons.mp hp).elim
          (fun e ↦ e ▸ neg_bmod_mem_piSet_iff.mpr hnot) (hpairs p), ?_⟩
      rw [BhFormula.isPropositionalTautology_iff]
      intro v
      have htv := htaut v
      simp only [BhFormula.conjList_cons, List.map_cons, BhFormula.disjList_cons,
        BhFormula.propEval_imp, BhFormula.propEval_and, BhFormula.propEval_neg,
        BhFormula.propEval_or, BhFormula.propEval_bot] at htv ⊢
      intro hbot hcl
      by_cases hv : BhFormula.propEval v (φ₁.bmod ψ₁)
      · exact Or.inl hv
      · exact Or.inr (htv (fun htl ↦ hbot ⟨hv, htl⟩) hcl)

/-- Corollary 7.19, second claim: if `Bh+` (`p₀ ≠ q₀`) is sound w.r.t. `(ℚ, betweenOfLt)` and `x`
is irrational, then `Λ_x ∪ Π_x` is `Bh+`-consistent. -/
theorem consistent_lambdaSet_union_piSet {p₀ q₀ : P} (hpq : p₀ ≠ q₀)
    {propVal : P → Set ℚ} {nomVal : Ω → ℚ}
    (hsound : IsSoundWrtModel p₀ q₀ (betweenOfLt : ℚ → ℚ → ℚ → Prop) propVal nomVal)
    {x : ℝ} (hx : Irrational x) :
    Consistent (BhpAx p₀ q₀) (lambdaSet propVal nomVal x ∪ piSet propVal nomVal x) := by
  rw [consistent_iff, setDerives_iff]
  rintro ⟨l, hl, hder⟩
  obtain ⟨lΛ, pairs, hlΛ, hpairs, htaut⟩ := split_lambda_pi_list l hl
  exact not_bhpProvable_imp_disjBmod hpq hsound hx (conjList_mem_lambdaSet hlΛ) pairs hpairs
    ((bhpProvable_iff p₀ q₀ _).mpr (BhDerives.taut_mp hder htaut))

end CompletenessForRealsLemmas

end Papers.arxiv_2410_20837
