/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrey Losev, Dmitrii Sheptunov, Xin Geng,
   "On induced L-infinity action of diffeomorphisms on Cochains", arXiv:2406.17922,
   https://arxiv.org/abs/2406.17922, DOI: https://doi.org/10.1016/j.geomphys.2025.105723.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Algebra.DifferentialGraded.LInfinityModule.Transfer
public import Papers.arxiv_2406_17922.Square.Action

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Homotopy-Transferred $L_\infty$-Module Structure on Square Cochains

Formalizes the full `DifferentialGraded.IsLInfinityModule` homotopy-transfer hierarchy for
Section 5 ("Square") of Losev, Sheptunov, and Geng (`arXiv:2406.17922`,
`L-infinity_action.tex`, Eqs. (112)–(122)), including the
Lie-algebra representation `lieDerivSquareHom`, the `ℤ`-gradings on `SquareForms` and
`SquareCochains`, the transferred alternating brackets `transferredBrackets`, automatic vanishing
for `4`-ary and higher brackets, explicit links from the `2`-ary bracket to the polarized
`(V, W)` formulas of `Square.Action`, and a nonzero `3`-ary alternating bracket witness `T₃`.

## Main declarations

* Representation and gradings: `Papers.arxiv_2406_17922.Square.lieDerivSquareHom`,
  `squareFormsGrading`, `squareCochainsGrading`, `squareCochainsDecomposeAddHom`,
  `instDecompositionSquareCochainsGrading`.
* Transferred `DifferentialGraded.IsLInfinityModule` structure and truncation:
  `Papers.arxiv_2406_17922.Square.transferredBrackets`, `isLInfinityModule_transferredBrackets`,
  `transferredBrackets_eq_zero_of_three_le`.
* Polarized `2`-ary bracket pairings and `3`-ary witness:
  `Papers.arxiv_2406_17922.Square.transferredBrackets_one_betaForm`,
  `transferredBrackets_one_gammaForm`, `cubic_transferredBracket_two_nonvanishing_witness`.

## Source correspondence

* `L-infinity_action.tex`, `\section{Square}`, Eqs. (112)–(122).

## Formalization Notes

None in this module (see `Square.Action` for discrepancies in Eqs. (119)–(121)).
-/

@[expose] public section

noncomputable section

open ContinuousAlternatingMap Filter MeasureTheory Set
open scoped DirectSum Topology Interval

namespace Papers.arxiv_2406_17922.Square

/-! ### 5. `DifferentialGraded.IsLInfinityModule` homotopy transfer and `3`-ary witness -/

section LInfinityTransfer

attribute [local instance 100] LieRing.ofAssociativeRing

/-- Lie-algebra representation `SquareVectorField →ₗ⁅ℝ⁆ Module.End ℝ SquareForms` via the
Cartan Lie derivative `lieDerivSquare`. -/
def lieDerivSquareHom : SquareVectorField →ₗ⁅ℝ⁆ Module.End ℝ SquareForms where
  toFun := lieDerivSquare
  map_add' V W := by
    refine LinearMap.ext fun ⟨g, f, e⟩ ↦ ?_
    refine Prod.ext (Subtype.ext (funext fun p ↦ ?_))
      (Prod.ext (Subtype.ext (funext fun p ↦ ?_)) (Subtype.ext (funext fun p ↦ ?_)))
    · exact TauCeti.lieDerivForm_add_left g.1
        (V.2.differentiable (by simp) p) (W.2.differentiable (by simp) p)
    · exact TauCeti.lieDerivForm_add_left f.1
        (V.2.differentiable (by simp) p) (W.2.differentiable (by simp) p)
    · exact TauCeti.lieDerivForm_add_left e.1
        (V.2.differentiable (by simp) p) (W.2.differentiable (by simp) p)
  map_smul' c V := by
    refine LinearMap.ext fun ⟨g, f, e⟩ ↦ ?_
    refine Prod.ext (Subtype.ext (funext fun p ↦ ?_))
      (Prod.ext (Subtype.ext (funext fun p ↦ ?_)) (Subtype.ext (funext fun p ↦ ?_)))
    · exact congrArg (fun φ ↦ φ p) (ExteriorCalculus.lieDerivForm_smul_left c V.1 g.1)
    · exact congrArg (fun φ ↦ φ p) (ExteriorCalculus.lieDerivForm_smul_left c V.1 f.1)
    · exact congrArg (fun φ ↦ φ p) (ExteriorCalculus.lieDerivForm_smul_left c V.1 e.1)
  map_lie' {V W} := by
    rw [LieRing.of_associative_ring_bracket, Module.End.mul_eq_comp, Module.End.mul_eq_comp]
    refine LinearMap.ext fun ⟨g, f, e⟩ ↦ ?_
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · exact (lieDeriv0_comm V W g).symm
    · exact (lieDeriv1_comm V W f).symm
    · exact (lieDeriv2_comm V W e).symm

@[simp] theorem lieDerivSquareHom_apply (V : SquareVectorField) :
    lieDerivSquareHom V = lieDerivSquare V := rfl

/-- Internal `ℤ`-grading on `SquareForms` concentrated in degrees `0`, `1`, and `2`. -/
def squareFormsGrading (q : ℤ) : Submodule ℝ SquareForms :=
  if q = 0 then Submodule.prod ⊤ (Submodule.prod ⊥ ⊥)
  else if q = 1 then Submodule.prod ⊥ (Submodule.prod ⊤ ⊥)
  else if q = 2 then Submodule.prod ⊥ (Submodule.prod ⊥ ⊤)
  else ⊥

/-- Internal `ℤ`-grading on `SquareCochains` concentrated in degrees `0`, `1`, and `2`. -/
def squareCochainsGrading (q : ℤ) : Submodule ℝ SquareCochains :=
  if q = 0 then Submodule.prod ⊤ (Submodule.prod ⊥ ⊥)
  else if q = 1 then Submodule.prod ⊥ (Submodule.prod ⊤ ⊥)
  else if q = 2 then Submodule.prod ⊥ (Submodule.prod ⊥ ⊤)
  else ⊥

/-- Additive decomposition homomorphism for `squareCochainsGrading`. -/
def squareCochainsDecomposeAddHom :
    SquareCochains →+ ⨁ q : ℤ, squareCochainsGrading q where
  toFun c :=
    DirectSum.of (fun q ↦ squareCochainsGrading q) 0
        ⟨(c.1, 0, 0), by simp [squareCochainsGrading]⟩ +
      DirectSum.of (fun q ↦ squareCochainsGrading q) 1
        ⟨(0, c.2.1, 0), by simp [squareCochainsGrading]⟩ +
      DirectSum.of (fun q ↦ squareCochainsGrading q) 2
        ⟨(0, 0, c.2.2), by simp [squareCochainsGrading]⟩
  map_zero' := by
    have h0 : (⟨((0 : SquareCochains).1, 0, 0), by simp [squareCochainsGrading]⟩ :
        squareCochainsGrading 0) = 0 := rfl
    have h1 : (⟨(0, (0 : SquareCochains).2.1, 0), by simp [squareCochainsGrading]⟩ :
        squareCochainsGrading 1) = 0 := rfl
    have h2 : (⟨(0, 0, (0 : SquareCochains).2.2), by simp [squareCochainsGrading]⟩ :
        squareCochainsGrading 2) = 0 := rfl
    change DirectSum.of (fun q ↦ squareCochainsGrading q) 0
        ⟨((0 : SquareCochains).1, 0, 0), _⟩ +
      DirectSum.of (fun q ↦ squareCochainsGrading q) 1
        ⟨(0, (0 : SquareCochains).2.1, 0), _⟩ +
      DirectSum.of (fun q ↦ squareCochainsGrading q) 2
        ⟨(0, 0, (0 : SquareCochains).2.2), _⟩ = 0
    rw [h0, h1, h2, _root_.map_zero, _root_.map_zero, _root_.map_zero, add_zero, add_zero]
  map_add' c₁ c₂ := by
    have h0 : (⟨((c₁ + c₂).1, 0, 0), by simp [squareCochainsGrading]⟩ :
        squareCochainsGrading 0) =
        ⟨(c₁.1, 0, 0), by simp [squareCochainsGrading]⟩ +
          ⟨(c₂.1, 0, 0), by simp [squareCochainsGrading]⟩ := by ext <;> simp
    have h1 : (⟨(0, (c₁ + c₂).2.1, 0), by simp [squareCochainsGrading]⟩ :
        squareCochainsGrading 1) =
        ⟨(0, c₁.2.1, 0), by simp [squareCochainsGrading]⟩ +
          ⟨(0, c₂.2.1, 0), by simp [squareCochainsGrading]⟩ := by ext <;> simp
    have h2 : (⟨(0, 0, (c₁ + c₂).2.2), by simp [squareCochainsGrading]⟩ :
        squareCochainsGrading 2) =
        ⟨(0, 0, c₁.2.2), by simp [squareCochainsGrading]⟩ +
          ⟨(0, 0, c₂.2.2), by simp [squareCochainsGrading]⟩ := by ext <;> simp
    change DirectSum.of (fun q ↦ squareCochainsGrading q) 0 ⟨((c₁ + c₂).1, 0, 0), _⟩ +
      DirectSum.of (fun q ↦ squareCochainsGrading q) 1 ⟨(0, (c₁ + c₂).2.1, 0), _⟩ +
      DirectSum.of (fun q ↦ squareCochainsGrading q) 2 ⟨(0, 0, (c₁ + c₂).2.2), _⟩ =
      (DirectSum.of (fun q ↦ squareCochainsGrading q) 0 ⟨(c₁.1, 0, 0), _⟩ +
        DirectSum.of (fun q ↦ squareCochainsGrading q) 1 ⟨(0, c₁.2.1, 0), _⟩ +
        DirectSum.of (fun q ↦ squareCochainsGrading q) 2 ⟨(0, 0, c₁.2.2), _⟩) +
      (DirectSum.of (fun q ↦ squareCochainsGrading q) 0 ⟨(c₂.1, 0, 0), _⟩ +
        DirectSum.of (fun q ↦ squareCochainsGrading q) 1 ⟨(0, c₂.2.1, 0), _⟩ +
        DirectSum.of (fun q ↦ squareCochainsGrading q) 2 ⟨(0, 0, c₂.2.2), _⟩)
    rw [h0, h1, h2, map_add, map_add, map_add]
    abel

private lemma mem_squareFormsGrading_zero {η : SquareForms} :
    η ∈ squareFormsGrading 0 ↔ η.2.1 = 0 ∧ η.2.2 = 0 := by
  simp [squareFormsGrading, Prod.ext_iff]

private lemma mem_squareFormsGrading_one {η : SquareForms} :
    η ∈ squareFormsGrading 1 ↔ η.1 = 0 ∧ η.2.2 = 0 := by
  simp [squareFormsGrading]

private lemma mem_squareFormsGrading_two {η : SquareForms} :
    η ∈ squareFormsGrading 2 ↔ η.1 = 0 ∧ η.2.1 = 0 := by
  have h20 : (2 : ℤ) ≠ 0 := by decide
  have h21 : (2 : ℤ) ≠ 1 := by decide
  simp [squareFormsGrading, h20, h21]

private lemma mem_squareCochainsGrading_zero {c : SquareCochains} :
    c ∈ squareCochainsGrading 0 ↔ c.2.1 = 0 ∧ c.2.2 = 0 := by
  simp [squareCochainsGrading, Prod.ext_iff]

private lemma mem_squareCochainsGrading_one {c : SquareCochains} :
    c ∈ squareCochainsGrading 1 ↔ c.1 = 0 ∧ c.2.2 = 0 := by
  simp [squareCochainsGrading]

private lemma mem_squareCochainsGrading_two {c : SquareCochains} :
    c ∈ squareCochainsGrading 2 ↔ c.1 = 0 ∧ c.2.1 = 0 := by
  have h20 : (2 : ℤ) ≠ 0 := by decide
  have h21 : (2 : ℤ) ≠ 1 := by decide
  simp [squareCochainsGrading, h20, h21]

/-- Canonical direct-sum decomposition of `SquareCochains` into degrees `0`, `1`, and `2`. -/
instance instDecompositionSquareCochainsGrading :
    DirectSum.Decomposition squareCochainsGrading :=
  DirectSum.Decomposition.ofAddHom squareCochainsGrading squareCochainsDecomposeAddHom
    (AddMonoidHom.ext fun c ↦ by
      simp only [AddMonoidHom.comp_apply, AddMonoidHom.id_apply, squareCochainsDecomposeAddHom,
        AddMonoidHom.coe_mk, ZeroHom.coe_mk, _root_.map_add, DirectSum.coeAddMonoidHom_of]
      exact Prod.ext (by simp) (Prod.ext (by simp) (by simp)))
    (DirectSum.addHom_ext fun q x ↦ by
      simp only [AddMonoidHom.comp_apply, AddMonoidHom.id_apply, DirectSum.coeAddMonoidHom_of,
        squareCochainsDecomposeAddHom, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
      by_cases h0 : q = 0
      · subst h0
        have hx := mem_squareCochainsGrading_zero.mp x.2
        have hx0 : (⟨(x.1.1, 0, 0), mem_squareCochainsGrading_zero.mpr ⟨rfl, rfl⟩⟩ :
            squareCochainsGrading 0) = x :=
          Subtype.ext (Prod.ext rfl (Prod.ext hx.1.symm hx.2.symm))
        have hx1 : (⟨(0, x.1.2.1, 0), mem_squareCochainsGrading_one.mpr ⟨rfl, rfl⟩⟩ :
            squareCochainsGrading 1) = 0 :=
          Subtype.ext (Prod.ext rfl (Prod.ext hx.1 rfl))
        have hx2 : (⟨(0, 0, x.1.2.2), mem_squareCochainsGrading_two.mpr ⟨rfl, rfl⟩⟩ :
            squareCochainsGrading 2) = 0 :=
          Subtype.ext (Prod.ext rfl (Prod.ext rfl hx.2))
        rw [hx0, hx1, hx2, _root_.map_zero, _root_.map_zero, add_zero, add_zero]
      · by_cases h1 : q = 1
        · subst h1
          have hx := mem_squareCochainsGrading_one.mp x.2
          have hx0 : (⟨(x.1.1, 0, 0), mem_squareCochainsGrading_zero.mpr ⟨rfl, rfl⟩⟩ :
              squareCochainsGrading 0) = 0 :=
            Subtype.ext (Prod.ext hx.1 rfl)
          have hx1 : (⟨(0, x.1.2.1, 0), mem_squareCochainsGrading_one.mpr ⟨rfl, rfl⟩⟩ :
              squareCochainsGrading 1) = x :=
            Subtype.ext (Prod.ext hx.1.symm (Prod.ext rfl hx.2.symm))
          have hx2 : (⟨(0, 0, x.1.2.2), mem_squareCochainsGrading_two.mpr ⟨rfl, rfl⟩⟩ :
              squareCochainsGrading 2) = 0 :=
            Subtype.ext (Prod.ext rfl (Prod.ext rfl hx.2))
          rw [hx0, hx1, hx2, _root_.map_zero, _root_.map_zero, zero_add, add_zero]
        · by_cases h2 : q = 2
          · subst h2
            have hx := mem_squareCochainsGrading_two.mp x.2
            have hx0 : (⟨(x.1.1, 0, 0), mem_squareCochainsGrading_zero.mpr ⟨rfl, rfl⟩⟩ :
                squareCochainsGrading 0) = 0 :=
              Subtype.ext (Prod.ext hx.1 rfl)
            have hx1 : (⟨(0, x.1.2.1, 0), mem_squareCochainsGrading_one.mpr ⟨rfl, rfl⟩⟩ :
                squareCochainsGrading 1) = 0 :=
              Subtype.ext (Prod.ext rfl (Prod.ext hx.2 rfl))
            have hx2 : (⟨(0, 0, x.1.2.2), mem_squareCochainsGrading_two.mpr ⟨rfl, rfl⟩⟩ :
                squareCochainsGrading 2) = x :=
              Subtype.ext (Prod.ext hx.1.symm (Prod.ext hx.2.symm rfl))
            rw [hx0, hx1, hx2, _root_.map_zero, _root_.map_zero, zero_add, zero_add]
          · have hx := x.2
            simp only [squareCochainsGrading, h0, h1, h2, ↓reduceIte, Submodule.mem_bot] at hx
            have hx' : x = 0 := Subtype.ext hx
            subst hx'
            rw [ZeroMemClass.coe_zero, _root_.map_zero]
            exact squareCochainsDecomposeAddHom.map_zero)

private lemma squareCochainD_mem_grading ⦃q : ℤ⦄ ⦃y : SquareCochains⦄
    (hy : y ∈ squareCochainsGrading q) : squareCochainD y ∈ squareCochainsGrading (q + 1) := by
  by_cases h0 : q = 0
  · subst h0
    rw [zero_add, mem_squareCochainsGrading_one]
    have hy0 := mem_squareCochainsGrading_zero.mp hy
    refine ⟨rfl, ?_⟩
    simp [squareCochainD_apply, hy0.1]
  · by_cases h1 : q = 1
    · subst h1
      rw [show (1 + 1 : ℤ) = 2 from rfl, mem_squareCochainsGrading_two]
      have hy1 := mem_squareCochainsGrading_one.mp hy
      refine ⟨rfl, funext fun _ ↦ ?_⟩
      simp [squareCochainD_apply, hy1.1]
    · have hbot : squareCochainD y = 0 := by
        by_cases h2 : q = 2
        · subst h2
          have hy2 := mem_squareCochainsGrading_two.mp hy
          exact Prod.ext rfl (Prod.ext (funext fun _ ↦ by simp [hy2.1]) (by simp [hy2.2]))
        · simp only [squareCochainsGrading, h0, h1, h2, ↓reduceIte, Submodule.mem_bot] at hy
          subst hy
          exact Prod.ext rfl (Prod.ext (funext fun _ ↦ by simp) (by simp))
      rw [hbot]; exact zero_mem _

private lemma inclZ_mem_squareFormsGrading ⦃q : ℤ⦄ ⦃y : SquareCochains⦄
    (hy : y ∈ squareCochainsGrading q) :
    squareContraction.toLinearContraction.incl y ∈ squareFormsGrading q := by
  by_cases h0 : q = 0
  · subst h0
    have hy0 := mem_squareCochainsGrading_zero.mp hy
    rw [mem_squareFormsGrading_zero]
    change (inclZ y).2.1 = 0 ∧ (inclZ y).2.2 = 0
    simp [inclZ_apply, hy0.1, hy0.2]
  · by_cases h1 : q = 1
    · subst h1
      have hy1 := mem_squareCochainsGrading_one.mp hy
      rw [mem_squareFormsGrading_one]
      change (inclZ y).1 = 0 ∧ (inclZ y).2.2 = 0
      simp [inclZ_apply, hy1.1, hy1.2]
    · by_cases h2 : q = 2
      · subst h2
        have hy2 := mem_squareCochainsGrading_two.mp hy
        rw [mem_squareFormsGrading_two]
        change (inclZ y).1 = 0 ∧ (inclZ y).2.1 = 0
        simp [inclZ_apply, hy2.1, hy2.2]
      · simp only [squareCochainsGrading, h0, h1, h2, ↓reduceIte, Submodule.mem_bot] at hy
        subst hy; simp [zero_mem]

private lemma projZ_mem_squareCochainsGrading ⦃q : ℤ⦄ ⦃η : SquareForms⦄
    (hη : η ∈ squareFormsGrading q) :
    squareContraction.toLinearContraction.proj η ∈ squareCochainsGrading q := by
  by_cases h0 : q = 0
  · subst h0
    have hη0 := mem_squareFormsGrading_zero.mp hη
    rw [mem_squareCochainsGrading_zero]
    change (projZ η).2.1 = 0 ∧ (projZ η).2.2 = 0
    exact ⟨funext fun _ ↦ by simp [projZ_apply, hη0.1], by simp [projZ_apply, hη0.2]⟩
  · by_cases h1 : q = 1
    · subst h1
      have hη1 := mem_squareFormsGrading_one.mp hη
      rw [mem_squareCochainsGrading_one]
      change (projZ η).1 = 0 ∧ (projZ η).2.2 = 0
      exact ⟨funext fun _ ↦ by simp [projZ_apply, hη1.1], by simp [projZ_apply, hη1.2]⟩
    · by_cases h2 : q = 2
      · subst h2
        have hη2 := mem_squareFormsGrading_two.mp hη
        rw [mem_squareCochainsGrading_two]
        change (projZ η).1 = 0 ∧ (projZ η).2.1 = 0
        exact ⟨funext fun _ ↦ by simp [projZ_apply, hη2.1],
          funext fun _ ↦ by simp [projZ_apply, hη2.2]⟩
      · simp only [squareFormsGrading, h0, h1, h2, ↓reduceIte, Submodule.mem_bot] at hη
        subst hη; simp [zero_mem]

private lemma homotopy_mem_squareFormsGrading ⦃q : ℤ⦄ ⦃η : SquareForms⦄
    (hη : η ∈ squareFormsGrading q) :
    squareContraction.toLinearContraction.homotopy η ∈ squareFormsGrading (q - 1) := by
  by_cases h0 : q = 0
  · subst h0
    have hη0 := mem_squareFormsGrading_zero.mp hη
    have hc0 : squareContraction.toLinearContraction.homotopy η = 0 := by
      change squareHomotopy η = 0
      rw [show η = (η.1, 0, 0) from Prod.ext rfl (Prod.ext hη0.1 hη0.2)]
      simp
    rw [hc0]; exact zero_mem _
  · by_cases h1 : q = 1
    · subst h1
      have hη1 := mem_squareFormsGrading_one.mp hη
      rw [sub_self, mem_squareFormsGrading_zero]
      change (squareHomotopy (η.1, η.2.1, η.2.2)).2.1 = 0 ∧
        (squareHomotopy (η.1, η.2.1, η.2.2)).2.2 = 0
      rw [squareHomotopy_apply]
      simp [hη1.2]
    · by_cases h2 : q = 2
      · subst h2
        have hη2 := mem_squareFormsGrading_two.mp hη
        rw [show (2 - 1 : ℤ) = 1 from rfl, mem_squareFormsGrading_one]
        change (squareHomotopy (η.1, η.2.1, η.2.2)).1 = 0 ∧
          (squareHomotopy (η.1, η.2.1, η.2.2)).2.2 = 0
        rw [squareHomotopy_apply]
        simp [hη2.2]
      · simp only [squareFormsGrading, h0, h1, h2, ↓reduceIte, Submodule.mem_bot] at hη
        subst hη; simp [zero_mem]

private lemma lieDerivSquareHom_mem_grading (V : SquareVectorField) ⦃q : ℤ⦄ ⦃η : SquareForms⦄
    (hη : η ∈ squareFormsGrading q) : lieDerivSquareHom V η ∈ squareFormsGrading q := by
  by_cases h0 : q = 0
  · subst h0
    have hη0 := mem_squareFormsGrading_zero.mp hη
    rw [mem_squareFormsGrading_zero]
    change (lieDerivSquare V (η.1, η.2.1, η.2.2)).2.1 = 0 ∧
      (lieDerivSquare V (η.1, η.2.1, η.2.2)).2.2 = 0
    rw [lieDerivSquare_apply]
    simp [hη0.1, hη0.2]
  · by_cases h1 : q = 1
    · subst h1
      have hη1 := mem_squareFormsGrading_one.mp hη
      rw [mem_squareFormsGrading_one]
      change (lieDerivSquare V (η.1, η.2.1, η.2.2)).1 = 0 ∧
        (lieDerivSquare V (η.1, η.2.1, η.2.2)).2.2 = 0
      rw [lieDerivSquare_apply]
      simp [hη1.1, hη1.2]
    · by_cases h2 : q = 2
      · subst h2
        have hη2 := mem_squareFormsGrading_two.mp hη
        rw [mem_squareFormsGrading_two]
        change (lieDerivSquare V (η.1, η.2.1, η.2.2)).1 = 0 ∧
          (lieDerivSquare V (η.1, η.2.1, η.2.2)).2.1 = 0
        rw [lieDerivSquare_apply]
        simp [hη2.1, hη2.2]
      · simp only [squareFormsGrading, h0, h1, h2, ↓reduceIte, Submodule.mem_bot] at hη
        subst hη; simp [zero_mem]

private lemma squareD_comp_lieDerivSquareHom (V : SquareVectorField) :
    squareD ∘ₗ lieDerivSquareHom V = lieDerivSquareHom V ∘ₗ squareD :=
  squareD_comm_lieDerivSquare V

/-- Full family of homotopy-transferred $L_\infty$-module brackets on Whitney square cochains
`SquareCochains` over `SquareVectorField`. -/
def transferredBrackets (p : ℕ) :
    AlternatingMap ℝ SquareVectorField (Module.End ℝ SquareCochains) (Fin (p + 1)) :=
  DifferentialGraded.homotopyTransferBracket
    squareContraction.toLinearContraction lieDerivSquareHom p

/-- The transferred brackets `transferredBrackets` endow `(SquareCochains, squareCochainD)` with a
genuine `DifferentialGraded.IsLInfinityModule` structure over `SquareVectorField`. -/
theorem isLInfinityModule_transferredBrackets :
    DifferentialGraded.IsLInfinityModule squareCochainsGrading squareCochainD transferredBrackets :=
  DifferentialGraded.isLInfinityModule_homotopyTransfer squareContraction.toLinearContraction
    squareD_comp_squareD squareFormsGrading squareCochainsGrading
    squareCochainD_mem_grading inclZ_mem_squareFormsGrading projZ_mem_squareCochainsGrading
    homotopy_mem_squareFormsGrading lieDerivSquareHom lieDerivSquareHom_mem_grading
    squareD_comp_lieDerivSquareHom

/-- Quartic and higher-bracket vanishing on `[0, 1]²`: every transferred bracket with
`p + 1 ≥ 4` vector-field inputs (`3 ≤ p`) vanishes identically on `SquareCochains`. -/
theorem transferredBrackets_eq_zero_of_three_le {p : ℕ} (hp : 3 ≤ p) :
    transferredBrackets p = 0 := by
  refine DifferentialGraded.homotopyTransferBracket_eq_zero_of_bounded
    squareContraction.toLinearContraction squareD_comp_squareD squareFormsGrading
    squareCochainsGrading squareCochainD_mem_grading inclZ_mem_squareFormsGrading
    projZ_mem_squareCochainsGrading homotopy_mem_squareFormsGrading lieDerivSquareHom
    lieDerivSquareHom_mem_grading squareD_comp_lieDerivSquareHom
    (a := 0) (b := 2) (fun q _ ↦ ?_) (by omega)
  have h0 : q ≠ 0 := by omega
  have h1 : q ≠ 1 := by omega
  have h2 : q ≠ 2 := by omega
  simp [squareCochainsGrading, h0, h1, h2]

/-- The `2`-ary transferred bracket `transferredBrackets 1 ![V, W]` evaluated on the `j`-th edge
basis cochain recovers the antisymmetrized polarized pairing of
`evalAlpha_lieDeriv0_squareHomotopy1_lieDeriv1_betaForm_two`. -/
theorem transferredBrackets_one_betaForm (V W : SquareVectorField) (i j : Fin 4) :
    (transferredBrackets 1 ![V, W]
        ((0, fun k ↦ if k = j then 1 else 0, 0) : SquareCochains)).1 i =
      evalAlpha i (lieDeriv0 V (squareHomotopy1 (lieDeriv1 W (betaForm j)))) -
        evalAlpha i (lieDeriv0 W (squareHomotopy1 (lieDeriv1 V (betaForm j)))) := by
  have huniv : (Finset.univ : Finset (Equiv.Perm (Fin 2))) = {1, Equiv.swap (0 : Fin 2) 1} := by
    decide
  have hincl : squareContraction.incl ((0, fun k ↦ if k = j then 1 else 0, 0) : SquareCochains) =
      (0, betaForm j, 0) := by
    change inclZ ((0, fun k ↦ if k = j then 1 else 0, 0) : SquareCochains) = (0, betaForm j, 0)
    rw [inclZ_apply]
    refine Prod.ext (by simp) (Prod.ext ?_ (by simp))
    simp
  rw [transferredBrackets, DifferentialGraded.homotopyTransferBracket_apply, LinearMap.sum_apply,
    huniv, Finset.sum_insert (by decide), Finset.sum_singleton, Equiv.Perm.sign_one,
    Equiv.Perm.sign_swap (by decide), LinearMap.smul_apply, LinearMap.smul_apply, one_smul,
    Units.neg_smul, one_smul, ← sub_eq_add_neg, Prod.fst_sub, Pi.sub_apply]
  have h10 : (![V, W] ((1 : Equiv.Perm (Fin 2)) 0)) = V := rfl
  have h11 : Fin.tail (![V, W] ∘ ⇑(1 : Equiv.Perm (Fin 2))) 0 = W := rfl
  have hs0 : (![V, W] ((Equiv.swap (0 : Fin 2) 1) 0)) = W := rfl
  have hs1 : Fin.tail (![V, W] ∘ ⇑(Equiv.swap (0 : Fin 2) 1)) 0 = V := rfl
  simp only [LinearMap.comp_apply, DifferentialGraded.htOp_succ,
    DifferentialGraded.htOp_zero, Function.comp_apply, lieDerivSquareHom_apply, h10, h11, hs0, hs1]
  change (projZ (lieDerivSquare V (squareHomotopy (lieDerivSquare W
        (squareContraction.incl (0, fun k ↦ if k = j then 1 else 0, 0)))))).1 i -
      (projZ (lieDerivSquare W (squareHomotopy (lieDerivSquare V
        (squareContraction.incl (0, fun k ↦ if k = j then 1 else 0, 0)))))).1 i = _
  rw [hincl]
  simp [lieDerivSquare_apply, squareHomotopy_apply, projZ_apply]

/-- The `2`-ary transferred bracket `transferredBrackets 1 ![V, W]` evaluated on the area cochain
recovers the antisymmetrized edge pairing `⟨β^i, ξ(V, W) - ξ(W, V)⟩` of `xiFormTwo`. -/
theorem transferredBrackets_one_gammaForm (V W : SquareVectorField) (i : Fin 4) :
    (transferredBrackets 1 ![V, W] ((0, 0, 1) : SquareCochains)).2.1 i =
      evalBeta i (xiFormTwo V W) - evalBeta i (xiFormTwo W V) := by
  have huniv : (Finset.univ : Finset (Equiv.Perm (Fin 2))) = {1, Equiv.swap (0 : Fin 2) 1} := by
    decide
  have hincl : squareContraction.incl ((0, 0, 1) : SquareCochains) = (0, 0, gammaForm) := by
    change inclZ ((0, 0, 1) : SquareCochains) = (0, 0, gammaForm)
    rw [inclZ_apply]
    refine Prod.ext (by simp) (Prod.ext (by simp) (by simp))
  rw [transferredBrackets, DifferentialGraded.homotopyTransferBracket_apply, LinearMap.sum_apply,
    huniv, Finset.sum_insert (by decide), Finset.sum_singleton, Equiv.Perm.sign_one,
    Equiv.Perm.sign_swap (by decide), LinearMap.smul_apply, LinearMap.smul_apply, one_smul,
    Units.neg_smul, one_smul, ← sub_eq_add_neg, Prod.snd_sub, Prod.fst_sub, Pi.sub_apply]
  have h10 : (![V, W] ((1 : Equiv.Perm (Fin 2)) 0)) = V := rfl
  have h11 : Fin.tail (![V, W] ∘ ⇑(1 : Equiv.Perm (Fin 2))) 0 = W := rfl
  have hs0 : (![V, W] ((Equiv.swap (0 : Fin 2) 1) 0)) = W := rfl
  have hs1 : Fin.tail (![V, W] ∘ ⇑(Equiv.swap (0 : Fin 2) 1)) 0 = V := rfl
  simp only [LinearMap.comp_apply, DifferentialGraded.htOp_succ,
    DifferentialGraded.htOp_zero, Function.comp_apply, lieDerivSquareHom_apply, h10, h11, hs0, hs1]
  change (projZ (lieDerivSquare V (squareHomotopy (lieDerivSquare W
        (squareContraction.incl (0, 0, 1)))))).2.1 i -
      (projZ (lieDerivSquare W (squareHomotopy (lieDerivSquare V
        (squareContraction.incl (0, 0, 1)))))).2.1 i = _
  rw [hincl]
  simp [lieDerivSquare_apply, squareHomotopy_apply, projZ_apply, xiFormTwo_def]

private lemma integral_pow_zero (k : ℕ) (a : ℝ) :
    ∫ t in (0 : ℝ)..a, t ^ k = a ^ (k + 1) / ((k : ℝ) + 1) := by
  have hk : ((k : ℝ) + 1) ≠ 0 := by positivity
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun t : ℝ ↦ t ^ (k + 1) / ((k : ℝ) + 1))
    (fun t _ ↦ ((hasDerivAt_pow (k + 1) t).div_const ((k : ℝ) + 1)).congr_deriv (by
      push_cast; field_simp))
    ((continuous_pow k).intervalIntegrable 0 a)
  simpa using h

private lemma integral_two_mul (a : ℝ) : ∫ t in (0 : ℝ)..a, 2 * t = a ^ 2 := by
  rw [intervalIntegral.integral_const_mul,
    show (∫ x in (0 : ℝ)..a, x) = ∫ x in (0 : ℝ)..a, x ^ 1 from by simp, integral_pow_zero 1]
  simp only [Nat.cast_one]
  ring

private lemma lieDeriv2_constX_gammaForm : lieDeriv2 (monomialVecX 0 0) gammaForm = 0 := by
  ext p
  have hx : vecX (monomialVecX 0 0) = fun _ : ℝ × ℝ ↦ 1 := funext fun _ ↦ by simp
  have hy : vecY (monomialVecX 0 0) = fun _ : ℝ × ℝ ↦ 0 := funext fun _ ↦ by simp
  rw [form2Coeff_lieDeriv2_gammaForm, divVec_def, hx, hy]
  simp

private lemma lieDeriv2_constY_gammaForm : lieDeriv2 (monomialVecY 0 0) gammaForm = 0 := by
  ext p
  have hx : vecX (monomialVecY 0 0) = fun _ : ℝ × ℝ ↦ 0 := funext fun _ ↦ by simp
  have hy : vecY (monomialVecY 0 0) = fun _ : ℝ × ℝ ↦ 1 := funext fun _ ↦ by simp
  rw [form2Coeff_lieDeriv2_gammaForm, divVec_def, hx, hy]
  simp

private lemma homotopy2_lieDeriv2_x2_gammaForm (p : ℝ × ℝ) :
    form1CoeffX (squareHomotopy2 (lieDeriv2 (monomialVecX 2 0) gammaForm)) p =
      -(p.1 * p.2) + (1 / 2 : ℝ) * p.2 ∧
    form1CoeffY (squareHomotopy2 (lieDeriv2 (monomialVecX 2 0) gammaForm)) p =
      (1 / 2 : ℝ) * p.1 ^ 2 - (1 / 2 : ℝ) * p.1 := by
  have hdiv : divVec (monomialVecX 2 0) = fun q : ℝ × ℝ ↦ 2 * q.1 := by
    funext q
    have hx : HasFDerivAt (fun r : ℝ × ℝ ↦ r.1 ^ 2)
        ((2 * q.1) • ContinuousLinearMap.fst ℝ ℝ ℝ) q := by
      simpa [smul_eq_mul] using (hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := q)).pow 2
    have hx' : vecX (monomialVecX 2 0) = fun r : ℝ × ℝ ↦ r.1 ^ 2 := funext fun r ↦ by simp
    have hy' : vecY (monomialVecX 2 0) = fun _ : ℝ × ℝ ↦ 0 := funext fun r ↦ by simp
    rw [divVec_def, hx', hy', hx.fderiv]
    simp
  have hevg : evalGamma (lieDeriv2 (monomialVecX 2 0) gammaForm) = 1 := by
    rw [evalGamma_apply]
    simp_rw [form2Coeff_lieDeriv2_gammaForm, hdiv, intervalIntegral.integral_const,
      smul_eq_mul, sub_zero, one_mul, integral_two_mul]
    norm_num
  rw [squareHomotopy2_eq, hevg]
  simp only [form1CoeffX_sub, form1CoeffY_sub, form1CoeffX_smul, form1CoeffY_smul, form1CoeffX_add,
    form1CoeffY_add, form1CoeffX_homotopyI2, form1CoeffY_homotopyI2,
    form2Coeff_lieDeriv2_gammaForm, hdiv, form1CoeffX_betaForm_one, form1CoeffY_betaForm_one,
    form1CoeffX_betaForm_two, form1CoeffY_betaForm_two, intervalIntegral.integral_const,
    smul_eq_mul, sub_zero, integral_two_mul]
  constructor <;> ring

/-- Nonzero `3`-ary alternating transferred bracket witness on the unit square:
`T₃(∂_x, ∂_y, x² ∂_x)(0, 0, 1)` evaluates to `1 / 2 ≠ 0` at vertex `α^0 = (0, 0)`. -/
theorem cubic_transferredBracket_two_nonvanishing_witness :
    (transferredBrackets 2 ![monomialVecX 0 0, monomialVecY 0 0, monomialVecX 2 0]
      ((0, 0, 1) : SquareCochains)).1 0 = 1 / 2 := by
  let V₀ := monomialVecX 0 0
  let V₁ := monomialVecY 0 0
  let V₂ := monomialVecX 2 0
  let c := squareContraction.toLinearContraction
  have hincl : c.incl ((0, 0, 1) : SquareCochains) = (0, 0, gammaForm) := by
    change inclZ ((0, 0, 1) : SquareCochains) = (0, 0, gammaForm)
    rw [inclZ_apply]
    refine Prod.ext (by simp) (Prod.ext (by simp) (by simp))
  rw [transferredBrackets, DifferentialGraded.homotopyTransferBracket_apply, LinearMap.sum_apply]
  have hvanish : ∀ σ : Equiv.Perm (Fin 3), σ 2 ≠ 2 →
      (c.proj ∘ₗ DifferentialGraded.htOp c lieDerivSquareHom 2 (![V₀, V₁, V₂] ∘ σ) ∘ₗ c.incl)
        ((0, 0, 1) : SquareCochains) = 0 := fun σ hσ ↦ by
    simp only [LinearMap.comp_apply, hincl, DifferentialGraded.htOp_succ,
      DifferentialGraded.htOp_zero, Function.comp_apply, lieDerivSquareHom_apply,
      lieDerivSquare_apply]
    have h2eq : Fin.tail (Fin.tail (![V₀, V₁, V₂] ∘ ⇑σ)) 0 = ![V₀, V₁, V₂] (σ 2) := rfl
    have hkill : lieDeriv2 (![V₀, V₁, V₂] (σ 2)) gammaForm = 0 := by
      have h01 : σ 2 = 0 ∨ σ 2 = 1 := match h2 : σ 2 with
        | 0 => Or.inl rfl
        | 1 => Or.inr rfl
        | 2 => False.elim (hσ h2)
      rcases h01 with h01 | h01
      · rw [h01]; exact lieDeriv2_constX_gammaForm
      · rw [h01]; exact lieDeriv2_constY_gammaForm
    rw [h2eq, hkill, _root_.map_zero (lieDeriv0 _), _root_.map_zero (lieDeriv1 _)]
    have hz : ((0 : SquareForm0), (0 : SquareForm1), (0 : SquareForm2)) = 0 := rfl
    rw [hz, _root_.map_zero c.homotopy, ← hz]
    simp only [lieDerivSquare_apply]
    rw [_root_.map_zero (lieDeriv0 _), _root_.map_zero (lieDeriv1 _),
      _root_.map_zero (lieDeriv2 _), hz, _root_.map_zero c.homotopy, ← hz]
    simp only [lieDerivSquare_apply]
    rw [_root_.map_zero (lieDeriv0 _), _root_.map_zero (lieDeriv1 _),
      _root_.map_zero (lieDeriv2 _), hz, _root_.map_zero c.proj]
  have hsplit : (∑ σ : Equiv.Perm (Fin 3),
      (Equiv.Perm.sign σ •
        (c.proj ∘ₗ DifferentialGraded.htOp c lieDerivSquareHom 2 (![V₀, V₁, V₂] ∘ σ) ∘ₗ c.incl))
        ((0, 0, 1) : SquareCochains)) =
      ∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin 3) ↦ σ 2 = 2),
        Equiv.Perm.sign σ •
          (c.proj ∘ₗ DifferentialGraded.htOp c lieDerivSquareHom 2 (![V₀, V₁, V₂] ∘ σ) ∘ₗ c.incl)
            ((0, 0, 1) : SquareCochains) := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun σ : Equiv.Perm (Fin 3) ↦ σ 2 = 2)]
    have hzero : (∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin 3) ↦ ¬ σ 2 = 2),
        (Equiv.Perm.sign σ •
          (c.proj ∘ₗ DifferentialGraded.htOp c lieDerivSquareHom 2 (![V₀, V₁, V₂] ∘ σ) ∘ₗ c.incl))
          ((0, 0, 1) : SquareCochains)) = 0 :=
      Finset.sum_eq_zero fun σ hσ ↦ by
        rw [LinearMap.smul_apply, hvanish σ (Finset.mem_filter.mp hσ).2, smul_zero]
    rw [hzero, add_zero]
    rfl
  have hfilt : Finset.univ.filter (fun σ : Equiv.Perm (Fin 3) ↦ σ 2 = 2) =
      {1, Equiv.swap (0 : Fin 3) 1} := by decide
  rw [hsplit, hfilt, Finset.sum_insert (by decide), Finset.sum_singleton, Equiv.Perm.sign_one,
    Equiv.Perm.sign_swap (by decide), one_smul, Units.neg_smul, one_smul, ← sub_eq_add_neg]
  have hswap01 :
      (c.proj ∘ₗ DifferentialGraded.htOp c lieDerivSquareHom 2
          (![V₀, V₁, V₂] ∘ Equiv.swap (0 : Fin 3) 1) ∘ₗ c.incl)
        ((0, 0, 1) : SquareCochains) = 0 := by
    let u := squareHomotopy2 (lieDeriv2 V₂ gammaForm)
    have huX : form1CoeffX u = fun q : ℝ × ℝ ↦ -(q.1 * q.2) + (1 / 2 : ℝ) * q.2 :=
      funext fun q ↦ (homotopy2_lieDeriv2_x2_gammaForm q).1
    have huY : form1CoeffY u = fun q : ℝ × ℝ ↦ (1 / 2 : ℝ) * q.1 ^ 2 - (1 / 2 : ℝ) * q.1 :=
      funext fun q ↦ (homotopy2_lieDeriv2_x2_gammaForm q).2
    have hLdx : lieDeriv1 V₀ u =
        (1 / 2 : ℝ) • betaForm 1 + betaForm 2 + (1 / 2 : ℝ) • betaForm 3 := by
      let fstCLM : (ℝ × ℝ) →L[ℝ] ℝ := ContinuousLinearMap.fst ℝ ℝ ℝ
      let sndCLM : (ℝ × ℝ) →L[ℝ] ℝ := ContinuousLinearMap.snd ℝ ℝ ℝ
      have hduX : ∀ p : ℝ × ℝ, fderiv ℝ (form1CoeffX u) p (1, 0) = -p.2 := fun p ↦ by
        have h : HasFDerivAt (fun q : ℝ × ℝ ↦ -(q.1 * q.2) + (1 / 2 : ℝ) * q.2)
            ((-p.2) • fstCLM + (-p.1 + 1 / 2) • sndCLM) p := by
          have h' := ((hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := p)).mul
            hasFDerivAt_snd).neg.add (hasFDerivAt_snd.const_mul (1 / 2 : ℝ))
          convert h' using 1
          refine ContinuousLinearMap.ext fun ⟨a, b⟩ ↦ by simp [fstCLM, sndCLM]; ring
        rw [huX, h.fderiv]; simp [fstCLM, sndCLM]
      have hduY : ∀ p : ℝ × ℝ, fderiv ℝ (form1CoeffY u) p (1, 0) = p.1 - 1 / 2 := fun p ↦ by
        have h : HasFDerivAt (fun q : ℝ × ℝ ↦ (1 / 2 : ℝ) * q.1 ^ 2 - (1 / 2 : ℝ) * q.1)
            ((p.1 - 1 / 2) • fstCLM) p := by
          have h' := ((hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := p)).pow 2 |>.const_mul
            (1 / 2 : ℝ)).sub (hasFDerivAt_fst.const_mul (1 / 2 : ℝ))
          convert h' using 1
          refine ContinuousLinearMap.ext fun ⟨a, b⟩ ↦ by simp [fstCLM]; ring
        rw [huY, h.fderiv]; simp [fstCLM]
      have hcart : lieDeriv1 V₀ u = interior2 V₀ (d1 u) + d0 (interior1 V₀ u) :=
        lieDeriv1_eq_cartan V₀ u
      have hint : interior1 V₀ u = mkForm0 (form1CoeffX u) (contDiff_form1CoeffX u) := by
        ext q; simp [V₀]
      have hval : form0Val (mkForm0 (form1CoeffX u) (contDiff_form1CoeffX u)) = form1CoeffX u :=
        funext fun q ↦ form0Val_mkForm0 _ _ q
      ext ⟨x, y⟩
      · have hX : form1CoeffX (lieDeriv1 V₀ u) (x, y) = -y := by
          rw [hcart, form1CoeffX_add, form1CoeffX_interior2, form1CoeffX_d0, hint, hval,
            hduX (x, y)]
          simp [V₀]
        rw [hX]; simp
      · have hY : form1CoeffY (lieDeriv1 V₀ u) (x, y) = x - 1 / 2 := by
          rw [hcart, form1CoeffY_add, form1CoeffY_interior2, form1CoeffY_d0, hint, hval,
            form2Coeff_d1]
          have hduX_y : fderiv ℝ (form1CoeffX u) (x, y) (0, 1) = -x + 1 / 2 := by
            have h : HasFDerivAt (fun q : ℝ × ℝ ↦ -(q.1 * q.2) + (1 / 2 : ℝ) * q.2)
                ((-y) • fstCLM + (-x + 1 / 2) • sndCLM) (x, y) := by
              have h' := ((hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := (x, y))).mul
                hasFDerivAt_snd).neg.add (hasFDerivAt_snd.const_mul (1 / 2 : ℝ))
              convert h' using 1
              refine ContinuousLinearMap.ext fun ⟨a, b⟩ ↦ by simp [fstCLM, sndCLM]; ring
            rw [huX, h.fderiv]; simp [fstCLM, sndCLM]
          rw [hduX_y, hduY (x, y)]
          simp [V₀]
        rw [hY]; simp; ring
    have hincl_b : ((0 : SquareForm0), (1 / 2 : ℝ) • betaForm 1 + betaForm 2 +
        (1 / 2 : ℝ) • betaForm 3, (0 : SquareForm2)) =
        inclZ (0, ![0, 1 / 2, 1, 1 / 2], 0) := by
      refine Prod.ext (by simp) (Prod.ext ?_ (by simp))
      simp [inclZ_apply, Fin.sum_univ_four]
    have hkill1 : squareHomotopy1 (lieDeriv1 V₀ u) = 0 := by
      rw [hLdx]
      have hhi := LinearMap.congr_fun squareContraction.homotopy_comp_incl
        (0, ![0, 1 / 2, 1, 1 / 2], 0)
      have hhi' : squareHomotopy (inclZ (0, ![0, 1 / 2, 1, 1 / 2], 0)) = 0 := hhi
      rw [← hincl_b, squareHomotopy_apply] at hhi'
      exact congrArg Prod.fst hhi'
    simp only [LinearMap.comp_apply, hincl, DifferentialGraded.htOp_succ,
      DifferentialGraded.htOp_zero, Function.comp_apply, Equiv.swap_apply_left,
      Matrix.cons_val_zero, Matrix.cons_val_one, lieDerivSquareHom_apply, lieDerivSquare_apply,
      show c.homotopy = squareHomotopy from rfl, squareHomotopy_apply]
    have hs1 : Fin.tail (![V₀, V₁, V₂] ∘ ⇑(Equiv.swap (0 : Fin 3) 1)) 0 = V₀ := rfl
    have hs2 : Fin.tail (Fin.tail (![V₀, V₁, V₂] ∘ ⇑(Equiv.swap (0 : Fin 3) 1))) 0 = V₂ := rfl
    rw [hs1, hs2, show squareHomotopy2 (lieDeriv2 V₂ gammaForm) = u from rfl, hkill1,
      _root_.map_zero (lieDeriv0 V₁), _root_.map_zero (lieDeriv2 V₀),
      _root_.map_zero squareHomotopy2, _root_.map_zero (lieDeriv1 V₁),
      _root_.map_zero (lieDeriv2 V₁)]
    have hz : ((0 : SquareForm0), (0 : SquareForm1), (0 : SquareForm2)) = 0 := rfl
    rw [hz]
    exact _root_.map_zero c.proj
  have hterm1 :
      ((c.proj ∘ₗ DifferentialGraded.htOp c lieDerivSquareHom 2
        (![V₀, V₁, V₂] ∘ ⇑(1 : Equiv.Perm (Fin 3))) ∘ₗ c.incl)
          ((0, 0, 1) : SquareCochains)).1 0 = 1 / 2 := by
    let u := squareHomotopy2 (lieDeriv2 V₂ gammaForm)
    have huX : form1CoeffX u = fun q : ℝ × ℝ ↦ -(q.1 * q.2) + (1 / 2 : ℝ) * q.2 :=
      funext fun q ↦ (homotopy2_lieDeriv2_x2_gammaForm q).1
    have huY : form1CoeffY u = fun q : ℝ × ℝ ↦ (1 / 2 : ℝ) * q.1 ^ 2 - (1 / 2 : ℝ) * q.1 :=
      funext fun q ↦ (homotopy2_lieDeriv2_x2_gammaForm q).2
    have hLdy : form1CoeffX (lieDeriv1 V₁ u) = (fun q : ℝ × ℝ ↦ 1 / 2 - q.1) ∧
        form1CoeffY (lieDeriv1 V₁ u) = 0 := by
      let fstCLM : (ℝ × ℝ) →L[ℝ] ℝ := ContinuousLinearMap.fst ℝ ℝ ℝ
      let sndCLM : (ℝ × ℝ) →L[ℝ] ℝ := ContinuousLinearMap.snd ℝ ℝ ℝ
      have hduX : ∀ p : ℝ × ℝ, fderiv ℝ (form1CoeffX u) p (0, 1) = 1 / 2 - p.1 := fun p ↦ by
        have h : HasFDerivAt (fun q : ℝ × ℝ ↦ -(q.1 * q.2) + (1 / 2 : ℝ) * q.2)
            ((-p.2) • fstCLM + (-p.1 + 1 / 2) • sndCLM) p := by
          have h' := ((hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := p)).mul
            hasFDerivAt_snd).neg.add (hasFDerivAt_snd.const_mul (1 / 2 : ℝ))
          convert h' using 1
          refine ContinuousLinearMap.ext fun ⟨a, b⟩ ↦ by simp [fstCLM, sndCLM]; ring
        rw [huX, h.fderiv]; simp [fstCLM, sndCLM]; ring
      have hduY : ∀ p : ℝ × ℝ, fderiv ℝ (form1CoeffY u) p (0, 1) = 0 := fun p ↦ by
        have h : HasFDerivAt (fun q : ℝ × ℝ ↦ (1 / 2 : ℝ) * q.1 ^ 2 - (1 / 2 : ℝ) * q.1)
            ((p.1 - 1 / 2) • fstCLM) p := by
          have h' := ((hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := p)).pow 2 |>.const_mul
            (1 / 2 : ℝ)).sub (hasFDerivAt_fst.const_mul (1 / 2 : ℝ))
          convert h' using 1
          refine ContinuousLinearMap.ext fun ⟨a, b⟩ ↦ by simp [fstCLM]; ring
        rw [huY, h.fderiv]; simp [fstCLM]
      have hcart := lieDeriv1_eq_cartan V₁ u
      have hint : interior1 V₁ u = mkForm0 (form1CoeffY u) (contDiff_form1CoeffY u) := by
        ext q; simp [V₁]
      have hval : form0Val (mkForm0 (form1CoeffY u) (contDiff_form1CoeffY u)) = form1CoeffY u :=
        funext fun q ↦ form0Val_mkForm0 _ _ q
      constructor <;> funext ⟨x, y⟩
      · have hduX_x : fderiv ℝ (form1CoeffX u) (x, y) (0, 1) = 1 / 2 - x := hduX (x, y)
        have hduY_x : fderiv ℝ (form1CoeffY u) (x, y) (1, 0) = x - 1 / 2 := by
          have h : HasFDerivAt (fun q : ℝ × ℝ ↦ (1 / 2 : ℝ) * q.1 ^ 2 - (1 / 2 : ℝ) * q.1)
              ((x - 1 / 2) • fstCLM) (x, y) := by
            have h' := ((hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := (x, y))).pow 2
              |>.const_mul (1 / 2 : ℝ)).sub (hasFDerivAt_fst.const_mul (1 / 2 : ℝ))
            convert h' using 1
            refine ContinuousLinearMap.ext fun ⟨a, b⟩ ↦ by simp [fstCLM]; ring
          rw [huY, h.fderiv]; simp [fstCLM]
        rw [hcart, form1CoeffX_add, form1CoeffX_interior2, form1CoeffX_d0, hint, hval,
          form2Coeff_d1, hduX_x, hduY_x]
        simp [V₁]
      · rw [hcart, form1CoeffY_add, form1CoeffY_interior2, form1CoeffY_d0, hint, hval, hduY (x, y)]
        simp [V₁]
    have hbeta0 : ∀ k : Fin 4, evalBeta k (lieDeriv1 V₁ u) = 0 := fun k ↦ by
      fin_cases k
      · change evalBeta 0 (lieDeriv1 V₁ u) = 0
        rw [evalBeta_zero, hLdy.1]
        have h := intervalIntegral.integral_sub (μ := volume) (a := (0 : ℝ)) (b := 1)
          (f := fun _ ↦ (1 / 2 : ℝ)) (g := fun t ↦ t)
          (continuous_const.intervalIntegrable _ _) (continuous_id.intervalIntegrable _ _)
        rw [h, intervalIntegral.integral_const,
          show ∫ t in (0 : ℝ)..1, t = 1 / 2 by
            rw [show (fun t : ℝ ↦ t) = fun t ↦ t ^ 1 from funext fun t ↦ (pow_one t).symm,
              integral_pow_zero 1]
            norm_num]
        norm_num
      · change evalBeta 1 (lieDeriv1 V₁ u) = 0
        rw [evalBeta_one, hLdy.2]
        simp
      · change evalBeta 2 (lieDeriv1 V₁ u) = 0
        rw [evalBeta_two, hLdy.1]
        have h := intervalIntegral.integral_sub (μ := volume) (a := (0 : ℝ)) (b := 1)
          (f := fun _ ↦ (1 / 2 : ℝ)) (g := fun t ↦ t)
          (continuous_const.intervalIntegrable _ _) (continuous_id.intervalIntegrable _ _)
        rw [h, intervalIntegral.integral_const,
          show ∫ t in (0 : ℝ)..1, t = 1 / 2 by
            rw [show (fun t : ℝ ↦ t) = fun t ↦ t ^ 1 from funext fun t ↦ (pow_one t).symm,
              integral_pow_zero 1]
            norm_num]
        norm_num
      · change evalBeta 3 (lieDeriv1 V₁ u) = 0
        rw [evalBeta_three, hLdy.2]
        simp
    have hhom1 : form0Val (squareHomotopy1 (lieDeriv1 V₁ u)) =
        fun q : ℝ × ℝ ↦ (1 / 2 : ℝ) * q.1 - (1 / 2 : ℝ) * q.1 ^ 2 := by
      have hzero : (∑ i : Fin 4, evalBeta i (lieDeriv1 V₁ u) • homotopyI1 (betaForm i)) = 0 :=
        Finset.sum_eq_zero fun i _ ↦ by rw [hbeta0 i, zero_smul]
      funext ⟨x, y⟩
      rw [squareHomotopy1_eq, hzero, sub_zero, form0Val_homotopyI1, hLdy.1, hLdy.2]
      simp only [Pi.zero_apply, intervalIntegral.integral_zero, add_zero]
      have h := intervalIntegral.integral_sub (μ := volume) (a := (0 : ℝ)) (b := x)
        (f := fun _ ↦ (1 / 2 : ℝ)) (g := fun t ↦ t)
        (continuous_const.intervalIntegrable _ _) (continuous_id.intervalIntegrable _ _)
      rw [h, intervalIntegral.integral_const,
        show ∫ t in (0 : ℝ)..x, t = x ^ 2 / 2 by
          rw [show (fun t : ℝ ↦ t) = fun t ↦ t ^ 1 from funext fun t ↦ (pow_one t).symm,
            integral_pow_zero 1]
          ring]
      ring
    simp only [LinearMap.comp_apply, hincl, DifferentialGraded.htOp_succ,
      DifferentialGraded.htOp_zero, Function.comp_apply, lieDerivSquareHom_apply,
      lieDerivSquare_apply, show c.homotopy = squareHomotopy from rfl, squareHomotopy_apply]
    have h10 : (![V₀, V₁, V₂] ((1 : Equiv.Perm (Fin 3)) 0)) = V₀ := rfl
    have h11 : Fin.tail (![V₀, V₁, V₂] ∘ ⇑(1 : Equiv.Perm (Fin 3))) 0 = V₁ := rfl
    have h12 : Fin.tail (Fin.tail (![V₀, V₁, V₂] ∘ ⇑(1 : Equiv.Perm (Fin 3)))) 0 = V₂ := rfl
    rw [h10, h11, h12]
    change evalAlpha 0 (lieDeriv0 V₀ (squareHomotopy1 (lieDeriv1 V₁ u))) = 1 / 2
    rw [evalAlpha_apply, form0Val_lieDeriv0, hhom1]
    have hfd : HasFDerivAt (fun q : ℝ × ℝ ↦ (1 / 2 : ℝ) * q.1 - (1 / 2 : ℝ) * q.1 ^ 2)
        ((1 / 2 - (squareVertex 0).1) • ContinuousLinearMap.fst ℝ ℝ ℝ) (squareVertex 0) := by
      have h' := (hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := squareVertex 0)).const_mul
        (1 / 2 : ℝ) |>.sub
        ((hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := squareVertex 0)).pow 2
          |>.const_mul (1 / 2 : ℝ))
      convert h' using 1
      refine ContinuousLinearMap.ext fun ⟨a, b⟩ ↦ by simp
    rw [hfd.fderiv]
    simp [V₀]
  rw [Prod.fst_sub, Pi.sub_apply, hterm1, hswap01, Prod.fst_zero, Pi.zero_apply, sub_zero]

end LInfinityTransfer

end Papers.arxiv_2406_17922.Square

end
