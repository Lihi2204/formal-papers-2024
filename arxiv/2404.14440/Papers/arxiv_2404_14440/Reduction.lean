module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amir Ali Ahmadi, Grigoriy Blekherman, Pablo
   A. Parrilo, "Convex Ternary Quartics Are SOS-Convex", arXiv:2404.14440,
   https://arxiv.org/abs/2404.14440, DOI: https://doi.org/10.1137/24m1655834. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_14440.BoundaryPerturbation

import PaperLib.Analysis.Calculus.QuantitativeSard.Federer
import PaperLib.Optimization.SumOfSquares.BivariateConvex
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Topology.Algebra.MvPolynomial
import TauCeti.RingTheory.MvPolynomial.Finrank

/-!
# Reduction Lemma for Convex Ternary Quartics

This module formalizes the general-position Sard–Federer argument and main Reduction Lemma from
Section 3.1 (`\subsection{Reduction}`) of Amir Ali Ahmadi, Grigoriy
Blekherman, and Pablo A. Parrilo, *Convex Ternary Quartics Are SOS-Convex* (`arXiv:2404.14440`,
`ternary_quartics_sosconvex.tex`), inside
`namespace Papers.arxiv_2404_14440`:

1. **Axis-degenerate `subspaceL a 0` basis and `C¹` parameterization**: for any `a ≠ 0`, an
   explicit `5`-element basis `axisZeroBasis a` spans `subspaceL a 0`, yielding two `C¹` maps
   `degenParam 0 1, degenParam 1 0 : ℝ⁸ → ℝ⁹` whose images cover the `9`-coordinate projections of
   all axis-degenerate boundary perturbations.
2. **Reduction Lemma**: combining boundary zero reduction and uniform
   `-X 2 ^ 4` pushing (from `BoundaryPerturbation.lean`) with
   `MeasureTheory.hausdorffMeasure_range_eq_zero_of_finrank_lt`, if
   `sosConvexFormCone (Fin 3) 4 ≠ convexFormCone (Fin 3) 4`, then there exist `a ≠ 0`, `b ≠ 0`,
   and `p ∈ faceTab a b` with `p ∉ sosConvexFormCone (Fin 3) 4`.

## Main declarations

* `Papers.arxiv_2404_14440.reduction_lemma`.

## Source correspondence

* Section 3.1 (`ternary_quartics_sosconvex.tex`, lines 941–1021):
  - `\label{lem:reduction}`: `Papers.arxiv_2404_14440.reduction_lemma`.

## Formalization Notes

* Uses `polyF0` (from `FaceDimension.lean`) rather than the flawed perturbation form on line 906,
  and works with the repaired four-kernel subspace `subspaceL` (line 895). See
  `README.md#formalization-notes`.
-/

public section

open MvPolynomial Optimization.SumOfSquares MeasureTheory Module
open scoped Matrix ContDiff ENNReal

namespace Papers.arxiv_2404_14440

/-! ### Part 1: Axis-degenerate `subspaceL a 0` basis and `C¹` parameterization -/

section DegenerateSubspaceAndMaps

private noncomputable def axisZeroBasis (a : ℝ) :
    Fin 5 → MvPolynomial.homogeneousSubmodule (Fin 3) ℝ 4 :=
  ![⟨X 0 ^ 4, by simpa using (isHomogeneous_X ℝ (0 : Fin 3)).pow 4⟩,
    ⟨(X 0 - C a * X 2) ^ 4, by
      have h1 : (X (0 : Fin 3) - C a * X 2 : MvPolynomial (Fin 3) ℝ).IsHomogeneous 1 :=
        (isHomogeneous_X ℝ 0).sub ((isHomogeneous_X ℝ 2).C_mul a)
      simpa using h1.pow 4⟩,
    ⟨X 1 ^ 4, by simpa using (isHomogeneous_X ℝ (1 : Fin 3)).pow 4⟩,
    ⟨X 1 ^ 3 * X 2, by
      simpa using ((isHomogeneous_X ℝ (1 : Fin 3)).pow 3).mul (isHomogeneous_X ℝ 2)⟩,
    ⟨X 1 ^ 2 * X 2 ^ 2, by
      simpa using ((isHomogeneous_X ℝ (1 : Fin 3)).pow 2).mul
        ((isHomogeneous_X ℝ (2 : Fin 3)).pow 2)⟩]

private lemma coeff_sub_C_mul_pow_four_eq_zero {a : ℝ} {e : Fin 3 →₀ ℕ} (he : e 1 ≠ 0) :
    ((X 0 - C a * X 2 : MvPolynomial (Fin 3) ℝ) ^ 4).coeff e = 0 := by
  have hexp : (X (0 : Fin 3) - C a * X 2 : MvPolynomial (Fin 3) ℝ) ^ 4 =
      monomial (mkExp 4 0 0) 1 -
      C (4 * a) * monomial (mkExp 3 0 1) 1 +
      C (6 * a ^ 2) * monomial (mkExp 2 0 2) 1 -
      C (4 * a ^ 3) * monomial (mkExp 1 0 3) 1 +
      C (a ^ 4) * monomial (mkExp 0 0 4) 1 := by
    simp only [monomial_mkExp_eq, map_mul, map_pow, map_ofNat]
    ring
  have hne : ∀ p q : ℕ, mkExp p 0 q ≠ e := fun p q h ↦ by
    have h1 := DFunLike.congr_fun h 1
    rw [mkExp_apply_one] at h1
    exact he h1.symm
  rw [hexp]
  simp only [AddMonoidAlgebra.coeff_add, AddMonoidAlgebra.coeff_sub, Finsupp.add_apply,
    Finsupp.sub_apply, coeff_C_mul, coeff_monomial, hne, ↓reduceIte, mul_zero, add_zero, sub_zero]

private lemma monomial_mkExp_mem_subspaceU1 {a b c : ℕ} (hab : a = 0 ∨ b = 0)
    (hdeg : a + b + c = 4) :
    (⟨monomial (mkExp a b c) (1 : ℝ), isHomogeneous_monomial 1
        (by rw [mkExp_degree, hdeg])⟩ :
      MvPolynomial.homogeneousSubmodule (Fin 3) ℝ 4) ∈ subspaceU1 := by
  have hcoeff : ∀ {e : Fin 3 →₀ ℕ}, e 0 ≠ 0 → e 1 ≠ 0 →
      (monomial (mkExp a b c) (1 : ℝ)).coeff e = 0 := fun {e} he0 he1 ↦ by
    rw [coeff_monomial, ite_eq_right]
    intro h
    rcases hab with rfl | rfl
    · have h0 := DFunLike.congr_fun h 0; rw [mkExp_apply_zero] at h0; exact he0 h0.symm
    · have h1 := DFunLike.congr_fun h 1; rw [mkExp_apply_one] at h1; exact he1 h1.symm
  rw [mem_subspaceU1_iff_coeff_eq_zero]
  exact ⟨hcoeff (by simp) (by simp), hcoeff (by simp) (by simp),
    hcoeff (by simp) (by simp), hcoeff (by simp) (by simp), hcoeff (by simp) (by simp)⟩

private lemma axisZeroBasis_mem_subspaceL (a : ℝ) (i : Fin 5) :
    axisZeroBasis a i ∈ subspaceL a 0 := by
  have hu1 : axisZeroBasis a i ∈ subspaceU1 := by
    fin_cases i <;> dsimp [axisZeroBasis]
    · convert monomial_mkExp_mem_subspaceU1 (a := 4) (b := 0) (c := 0) (Or.inr rfl) rfl
      simp [monomial_mkExp_eq]
    · rw [mem_subspaceU1_iff_coeff_eq_zero]
      exact ⟨coeff_sub_C_mul_pow_four_eq_zero (by simp),
        coeff_sub_C_mul_pow_four_eq_zero (by simp), coeff_sub_C_mul_pow_four_eq_zero (by simp),
        coeff_sub_C_mul_pow_four_eq_zero (by simp), coeff_sub_C_mul_pow_four_eq_zero (by simp)⟩
    · convert monomial_mkExp_mem_subspaceU1 (a := 0) (b := 4) (c := 0) (Or.inl rfl) rfl
      simp [monomial_mkExp_eq]
    · convert monomial_mkExp_mem_subspaceU1 (a := 0) (b := 3) (c := 1) (Or.inl rfl) rfl
      simp [monomial_mkExp_eq]
    · convert monomial_mkExp_mem_subspaceU1 (a := 0) (b := 2) (c := 2) (Or.inl rfl) rfl
      simp [monomial_mkExp_eq]
  have hev_lin : ∀ (u₀ u₁ u₂ : ℝ) (z w : Fin 3 → ℝ),
      (u₀ * z 0 + u₁ * z 1 + u₂ * z 2) * (u₀ * w 0 + u₁ * w 1 + u₂ * w 2) = 0 →
      ((hessianMatrix ((C u₀ * X 0 + C u₁ * X 1 + C u₂ * X 2) ^ 4)).map (eval z)) *ᵥ w = 0 :=
    fun u₀ u₁ u₂ z w hzw ↦ by
      ext p
      simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, hessianMatrix_apply, Pi.zero_apply,
        eval_pderiv_fourthPower_red]
      have hfac : (∑ q : Fin 3,
          12 * (u₀ * z 0 + u₁ * z 1 + u₂ * z 2) ^ 2 * ![u₀, u₁, u₂] p * ![u₀, u₁, u₂] q *
            w q) =
          12 * (u₀ * z 0 + u₁ * z 1 + u₂ * z 2) *
            ((u₀ * z 0 + u₁ * z 1 + u₂ * z 2) * (u₀ * w 0 + u₁ * w 1 + u₂ * w 2)) *
            ![u₀, u₁, u₂] p := by
        simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        ring
      rw [hfac, hzw, mul_zero, zero_mul]
  have hmon_mul : ∀ (b c : ℕ), 2 ≤ b → ∀ (z w : Fin 3 → ℝ), z 1 = 0 → w 1 = 0 →
      ((hessianMatrix (monomial (mkExp 0 b c) (1 : ℝ))).map (eval z)) *ᵥ w = 0 := by
    rintro (_ | _ | b') c hb z w hz hw
    · omega
    · omega
    · ext k
      simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, hessianMatrix_apply, Pi.zero_apply,
        eval_pderiv2_monomial_apply]
      simp only [Fin.sum_univ_three, hz, hw, Finsupp.tsub_apply, Finsupp.single_apply, Fin.isValue,
        mkExp_apply_zero, mkExp_apply_one, mkExp_apply_two]
      fin_cases k <;> simp
  have h13 : (X (1 : Fin 3) ^ 3 * X 2 : MvPolynomial (Fin 3) ℝ) = monomial (mkExp 0 3 1) 1 := by
    simp [monomial_mkExp_eq]
  have h22 :
      (X (1 : Fin 3) ^ 2 * X 2 ^ 2 : MvPolynomial (Fin 3) ℝ) = monomial (mkExp 0 2 2) 1 := by
    simp [monomial_mkExp_eq]
  rw [mem_subspaceL_iff]
  refine ⟨hu1, ?_, ?_⟩
  · fin_cases i
    · simpa [axisZeroBasis] using hev_lin 1 0 0 (Pi.single 2 1) ![a, 0, 1] (by simp)
    · simpa [axisZeroBasis, sub_eq_add_neg] using
        hev_lin 1 0 (-a) (Pi.single 2 1) ![a, 0, 1] (by simp)
    · simpa [axisZeroBasis] using hev_lin 0 1 0 (Pi.single 2 1) ![a, 0, 1] (by simp)
    · dsimp [axisZeroBasis]; rw [h13]; exact hmon_mul 3 1 (by decide) _ _ (by simp) (by simp)
    · dsimp [axisZeroBasis]; rw [h22]; exact hmon_mul 2 2 (by decide) _ _ (by simp) (by simp)
  · fin_cases i
    · simpa [axisZeroBasis] using hev_lin 1 0 0 ![a, 0, 1] (Pi.single 2 1) (by simp)
    · simpa [axisZeroBasis, sub_eq_add_neg] using
        hev_lin 1 0 (-a) ![a, 0, 1] (Pi.single 2 1) (by simp)
    · simpa [axisZeroBasis] using hev_lin 0 1 0 ![a, 0, 1] (Pi.single 2 1) (by simp)
    · dsimp [axisZeroBasis]; rw [h13]; exact hmon_mul 3 1 (by decide) _ _ (by simp) (by simp)
    · dsimp [axisZeroBasis]; rw [h22]; exact hmon_mul 2 2 (by decide) _ _ (by simp) (by simp)

private lemma axisZeroBasis_linearIndependent {a : ℝ} (ha : a ≠ 0) :
    LinearIndependent ℝ (axisZeroBasis a) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have hev : ∀ x₀ x₁ x₂ : ℝ,
      c 0 * x₀ ^ 4 + c 1 * (x₀ - a * x₂) ^ 4 + c 2 * x₁ ^ 4 +
        c 3 * (x₁ ^ 3 * x₂) + c 4 * (x₁ ^ 2 * x₂ ^ 2) = 0 := fun x₀ x₁ x₂ ↦ by
    have h0 := congrArg (fun g : MvPolynomial.homogeneousSubmodule (Fin 3) ℝ 4 ↦
      eval ![x₀, x₁, x₂] g.1) hc
    simp only [Fin.sum_univ_five, Submodule.coe_add, Submodule.coe_smul_of_tower,
      Submodule.coe_zero, map_add, smul_eq_C_mul, map_mul, eval_C, map_zero, map_pow, map_sub,
      eval_X, axisZeroBasis, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h0
    exact h0
  have ha0 := hev a 0 1; have h100 := hev 1 0 0; have h010 := hev 0 1 0
  have h011 := hev 0 1 1; have h01m := hev 0 1 (-1)
  norm_num at ha0 h100 h010 h011 h01m
  have hc0 : c 0 = 0 := ha0.resolve_right ha
  have hc1 : c 1 = 0 := by linarith
  have hc2 : c 2 = 0 := by linarith
  rw [hc1, hc2, zero_mul, zero_add, zero_add] at h011 h01m
  have hc3 : c 3 = 0 := by linarith
  have hc4 : c 4 = 0 := by linarith
  intro i; fin_cases i <;> assumption

private lemma exists_coeff_eq_of_mem_subspaceL_axis_zero {a : ℝ} (ha : a ≠ 0)
    {g : MvPolynomial.homogeneousSubmodule (Fin 3) ℝ 4} (hg : g ∈ subspaceL a 0) :
    ∃ α : Fin 5 → ℝ, g = ∑ i : Fin 5, α i • axisZeroBasis a i := by
  have hfin : FiniteDimensional ℝ (subspaceL a 0) :=
    FiniteDimensional.of_finrank_pos (by rw [finrank_subspaceL (Or.inl ha)]; omega)
  have hspan : Submodule.span ℝ (Set.range (axisZeroBasis a)) = subspaceL a 0 := by
    refine Submodule.eq_of_le_of_finrank_eq (Submodule.span_le.mpr ?_) ?_
    · rintro _ ⟨i, rfl⟩; exact axisZeroBasis_mem_subspaceL a i
    · rw [finrank_span_eq_card (axisZeroBasis_linearIndependent ha), Fintype.card_fin,
        finrank_subspaceL (Or.inl ha)]
  rw [← hspan, Submodule.mem_span_range_iff_exists_fun] at hg
  obtain ⟨α, rfl⟩ := hg
  exact ⟨α, rfl⟩

private noncomputable def shiftEquiv (u₀ u₁ : ℝ) : (Fin 3 → ℝ) ≃ₗ[ℝ] (Fin 3 → ℝ) where
  toFun x := ![x 0 + u₀ * x 2, x 1 + u₁ * x 2, x 2]
  map_add' x y := by ext i; fin_cases i <;> simp <;> ring
  map_smul' c x := by ext i; fin_cases i <;> simp <;> ring
  invFun y := ![y 0 - u₀ * y 2, y 1 - u₁ * y 2, y 2]
  left_inv x := by ext i; fin_cases i <;> simp
  right_inv y := by ext i; fin_cases i <;> simp

private lemma shiftEquiv_apply_e0 (u₀ u₁ : ℝ) :
    shiftEquiv u₀ u₁ (Pi.single 0 1) = Pi.single 0 1 := by
  ext i; fin_cases i <;> simp [shiftEquiv]

private lemma shiftEquiv_apply_e1 (u₀ u₁ : ℝ) :
    shiftEquiv u₀ u₁ (Pi.single 1 1) = Pi.single 1 1 := by
  ext i; fin_cases i <;> simp [shiftEquiv]

private lemma shiftEquiv_apply_e2 (u₀ u₁ : ℝ) :
    shiftEquiv u₀ u₁ (Pi.single 2 1) = ![u₀, u₁, 1] := by
  ext i; fin_cases i <;> simp [shiftEquiv]

private lemma shiftEquiv_apply_pt (u₀ u₁ a b : ℝ) :
    shiftEquiv u₀ u₁ ![a, b, 1] = ![a + u₀, b + u₁, 1] := by
  ext i; fin_cases i <;> simp [shiftEquiv]

private noncomputable def degFourAxisPoly (i₀ i₁ : Fin 3)
    (u₀ u₁ d α₀ α₁ α₂ α₃ α₄ : ℝ) : MvPolynomial (Fin 3) ℝ :=
  C α₀ * (X i₀ - C u₀ * X 2) ^ 4 +
    C α₁ * (X i₀ - C (u₀ + d) * X 2) ^ 4 +
    C α₂ * (X i₁ - C u₁ * X 2) ^ 4 +
    C α₃ * ((X i₁ - C u₁ * X 2) ^ 3 * X 2) +
    C α₄ * ((X i₁ - C u₁ * X 2) ^ 2 * X 2 ^ 2)

private lemma linearSubst_shiftEquiv_axisZero (u₀ u₁ a : ℝ) (α : Fin 5 → ℝ) :
    linearSubstOfLinearEquiv (shiftEquiv u₀ u₁).symm
        (∑ i : Fin 5, α i • (axisZeroBasis a i).1) =
      degFourAxisPoly 0 1 u₀ u₁ a (α 0) (α 1) (α 2) (α 3) (α 4) := by
  refine MvPolynomial.funext fun x ↦ ?_
  rw [eval_linearSubstOfLinearEquiv]
  simp only [Fin.sum_univ_five, map_add, map_mul, map_pow, map_sub, smul_eq_C_mul, eval_C,
    eval_X, axisZeroBasis, degFourAxisPoly, shiftEquiv, LinearEquiv.coe_symm_mk,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring

private lemma linearSubst_swapShiftEquiv_axisZero (u₀ u₁ b : ℝ) (α : Fin 5 → ℝ) :
    linearSubstOfLinearEquiv
        ((LinearEquiv.funCongrLeft ℝ ℝ (Equiv.swap (0 : Fin 3) 1)).trans
          (shiftEquiv u₀ u₁)).symm
        (∑ i : Fin 5, α i • (axisZeroBasis b i).1) =
      degFourAxisPoly 1 0 u₁ u₀ b (α 0) (α 1) (α 2) (α 3) (α 4) := by
  refine MvPolynomial.funext fun x ↦ ?_
  rw [eval_linearSubstOfLinearEquiv]
  simp only [Fin.sum_univ_five, map_add, map_mul, map_pow, map_sub, smul_eq_C_mul, eval_C,
    eval_X, axisZeroBasis, degFourAxisPoly, LinearEquiv.symm_trans_apply,
    LinearEquiv.funCongrLeft_symm, Equiv.symm_swap, LinearEquiv.funCongrLeft_apply,
    LinearMap.funLeft_apply, shiftEquiv, LinearEquiv.coe_symm_mk,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  have hs0 : (Equiv.swap (0 : Fin 3) 1) 0 = 1 := Equiv.swap_apply_left 0 1
  have hs1 : (Equiv.swap (0 : Fin 3) 1) 1 = 0 := Equiv.swap_apply_right 0 1
  have hs2 : (Equiv.swap (0 : Fin 3) 1) 2 = 2 := by decide
  rw [hs0, hs1, hs2]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring

private lemma contDiff_coeff_sub_pow_four (i : Fin 3) (e : Fin 3 →₀ ℕ)
    {t : (Fin 8 → ℝ) → ℝ} (ht : ContDiff ℝ 1 t) :
    ContDiff ℝ 1 (fun w ↦ ((X i - C (t w) * X 2) ^ 4).coeff e) := by
  have hexp : ∀ w, ((X i - C (t w) * X 2 : MvPolynomial (Fin 3) ℝ) ^ 4).coeff e =
      (X i ^ 4).coeff e - 4 * t w * (X i ^ 3 * X 2).coeff e +
        6 * t w ^ 2 * (X i ^ 2 * X 2 ^ 2).coeff e - 4 * t w ^ 3 * (X i * X 2 ^ 3).coeff e +
        t w ^ 4 * (X 2 ^ 4).coeff e := fun w ↦ by
    have hpoly : (X i - C (t w) * X 2 : MvPolynomial (Fin 3) ℝ) ^ 4 =
        X i ^ 4 - C (4 * t w) * (X i ^ 3 * X 2) + C (6 * t w ^ 2) * (X i ^ 2 * X 2 ^ 2) -
          C (4 * t w ^ 3) * (X i * X 2 ^ 3) + C (t w ^ 4) * X 2 ^ 4 := by
      simp only [map_mul, map_pow, map_ofNat]
      ring
    rw [hpoly]
    simp only [AddMonoidAlgebra.coeff_add, AddMonoidAlgebra.coeff_sub, Finsupp.add_apply,
      Finsupp.sub_apply, coeff_C_mul]
  simp_rw [hexp]
  fun_prop

private lemma contDiff_coeff_sub_cube_mul (i : Fin 3) (e : Fin 3 →₀ ℕ)
    {t : (Fin 8 → ℝ) → ℝ} (ht : ContDiff ℝ 1 t) :
    ContDiff ℝ 1 (fun w ↦ ((X i - C (t w) * X 2) ^ 3 * X 2).coeff e) := by
  have hexp : ∀ w, ((X i - C (t w) * X 2 : MvPolynomial (Fin 3) ℝ) ^ 3 * X 2).coeff e =
      (X i ^ 3 * X 2).coeff e - 3 * t w * (X i ^ 2 * X 2 ^ 2).coeff e +
        3 * t w ^ 2 * (X i * X 2 ^ 3).coeff e - t w ^ 3 * (X 2 ^ 4).coeff e := fun w ↦ by
    have hpoly : (X i - C (t w) * X 2 : MvPolynomial (Fin 3) ℝ) ^ 3 * X 2 =
        X i ^ 3 * X 2 - C (3 * t w) * (X i ^ 2 * X 2 ^ 2) +
          C (3 * t w ^ 2) * (X i * X 2 ^ 3) - C (t w ^ 3) * X 2 ^ 4 := by
      simp only [map_mul, map_pow, map_ofNat]
      ring
    rw [hpoly]
    simp only [AddMonoidAlgebra.coeff_add, AddMonoidAlgebra.coeff_sub, Finsupp.add_apply,
      Finsupp.sub_apply, coeff_C_mul]
  simp_rw [hexp]
  fun_prop

private lemma contDiff_coeff_sub_sq_mul (i : Fin 3) (e : Fin 3 →₀ ℕ)
    {t : (Fin 8 → ℝ) → ℝ} (ht : ContDiff ℝ 1 t) :
    ContDiff ℝ 1 (fun w ↦ ((X i - C (t w) * X 2) ^ 2 * X 2 ^ 2).coeff e) := by
  have hexp : ∀ w, ((X i - C (t w) * X 2 : MvPolynomial (Fin 3) ℝ) ^ 2 * X 2 ^ 2).coeff e =
      (X i ^ 2 * X 2 ^ 2).coeff e - 2 * t w * (X i * X 2 ^ 3).coeff e +
        t w ^ 2 * (X 2 ^ 4).coeff e := fun w ↦ by
    have hpoly : (X i - C (t w) * X 2 : MvPolynomial (Fin 3) ℝ) ^ 2 * X 2 ^ 2 =
        X i ^ 2 * X 2 ^ 2 - C (2 * t w) * (X i * X 2 ^ 3) + C (t w ^ 2) * X 2 ^ 4 := by
      simp only [map_mul, map_pow, map_ofNat]
      ring
    rw [hpoly]
    simp only [AddMonoidAlgebra.coeff_add, AddMonoidAlgebra.coeff_sub, Finsupp.add_apply,
      Finsupp.sub_apply, coeff_C_mul]
  simp_rw [hexp]
  fun_prop

private noncomputable def degenParam (i₀ i₁ : Fin 3) (w : Fin 8 → ℝ) (i : Fin 9) : ℝ :=
  (degFourAxisPoly i₀ i₁ (w 0) (w 1) (w 2) (w 3) (w 4) (w 5) (w 6) (w 7)).coeff (exp9 i)

private lemma contDiff_degenParam (i₀ i₁ : Fin 3) : ContDiff ℝ 1 (degenParam i₀ i₁) := by
  rw [contDiff_pi]
  intro i
  have hc : ∀ w : Fin 8 → ℝ, degenParam i₀ i₁ w i =
      w 3 * ((X i₀ - C (w 0) * X 2) ^ 4).coeff (exp9 i) +
      w 4 * ((X i₀ - C (w 0 + w 2) * X 2) ^ 4).coeff (exp9 i) +
      w 5 * ((X i₁ - C (w 1) * X 2) ^ 4).coeff (exp9 i) +
      w 6 * ((X i₁ - C (w 1) * X 2) ^ 3 * X 2).coeff (exp9 i) +
      w 7 * ((X i₁ - C (w 1) * X 2) ^ 2 * X 2 ^ 2).coeff (exp9 i) := fun w ↦ by
    simp [degenParam, degFourAxisPoly]
  simp_rw [hc]
  have hcoord : ∀ j : Fin 8, ContDiff ℝ 1 (fun w : Fin 8 → ℝ ↦ w j) :=
    fun j ↦ contDiff_apply ℝ (fun _ : Fin 8 ↦ ℝ) j
  have hterm0 : ContDiff ℝ 1 (fun w : Fin 8 → ℝ ↦
      w 3 * ((X i₀ - C (w 0) * X 2) ^ 4).coeff (exp9 i) +
      w 4 * ((X i₀ - C (w 0 + w 2) * X 2) ^ 4).coeff (exp9 i) +
      w 5 * ((X i₁ - C (w 1) * X 2) ^ 4).coeff (exp9 i) +
      w 6 * ((X i₁ - C (w 1) * X 2) ^ 3 * X 2).coeff (exp9 i)) :=
    ((((hcoord 3).mul (contDiff_coeff_sub_pow_four i₀ (exp9 i) (hcoord 0))).add
      ((hcoord 4).mul (contDiff_coeff_sub_pow_four i₀ (exp9 i) ((hcoord 0).add (hcoord 2))))).add
      ((hcoord 5).mul (contDiff_coeff_sub_pow_four i₁ (exp9 i) (hcoord 1)))).add
      ((hcoord 6).mul (contDiff_coeff_sub_cube_mul i₁ (exp9 i) (hcoord 1)))
  exact hterm0.add ((hcoord 7).mul (contDiff_coeff_sub_sq_mul i₁ (exp9 i) (hcoord 1)))

private lemma pull_axis_zero (g : MvPolynomial.homogeneousSubmodule (Fin 3) ℝ 4)
    (S2 : (Fin 3 → ℝ) ≃ₗ[ℝ] (Fin 3 → ℝ)) (dVal : ℝ) (hdVal : dVal ≠ 0) (hg : g ∈ faceU1)
    (h0 : S2 (Pi.single 0 1) = Pi.single 0 1 ∨ S2 (Pi.single 0 1) = Pi.single 1 1)
    (h1 : S2 (Pi.single 1 1) = Pi.single 1 1 ∨ S2 (Pi.single 1 1) = Pi.single 0 1)
    (hne : S2 (Pi.single 0 1) ≠ S2 (Pi.single 1 1))
    (h2 : eval (Sum.elim (S2 (Pi.single 2 1)) (S2 ![dVal, 0, 1])) (hessianForm g.1) = 0) :
    ∃ α : Fin 5 → ℝ,
      linearSubstOfLinearEquiv S2 g.1 = ∑ i : Fin 5, α i • (axisZeroBasis dVal i).1 := by
  let q : MvPolynomial.homogeneousSubmodule (Fin 3) ℝ 4 :=
    ⟨linearSubstOfLinearEquiv S2 g.1, (isHomogeneous_linearSubstOfLinearEquiv_iff S2).mpr g.2⟩
  have hq_conv : q ∈ convexFormCone (Fin 3) 4 := by
    rw [mem_convexFormCone_iff, convexOn_linearSubstOfLinearEquiv_iff]
    exact (mem_convexFormCone_iff 4 _).mp hg.1
  have hq_u1 : eval (Sum.elim (Pi.single 0 1) (Pi.single 1 1)) (hessianForm q.1) = 0 := by
    change eval (Sum.elim (Pi.single 0 1) (Pi.single 1 1))
      (hessianForm (linearSubstOfLinearEquiv S2 g.1)) = 0
    rw [eval_hessianForm_linearSubstOfLinearEquiv]
    rcases h0 with h00 | h01 <;> rcases h1 with h11 | h10
    · rw [h00, h11]; exact hg.2
    · exact absurd (h00.trans h10.symm) hne
    · exact absurd (h01.trans h11.symm) hne
    · rw [h01, h10]
      have hswap := congrArg (eval (Sum.elim (Pi.single 0 1) (Pi.single 1 1)))
        (factorSwapAlgEquiv_hessianForm_of_isHomogeneous_four g.2)
      rw [eval_factorSwapAlgEquiv] at hswap
      rw [hswap]; exact hg.2
  have hq_u2 : eval (Sum.elim (Pi.single 2 1) ![dVal, 0, 1]) (hessianForm q.1) = 0 := by
    change eval (Sum.elim (Pi.single 2 1) ![dVal, 0, 1])
      (hessianForm (linearSubstOfLinearEquiv S2 g.1)) = 0
    rw [eval_hessianForm_linearSubstOfLinearEquiv]; exact h2
  have hq_L : q ∈ subspaceL dVal 0 :=
    span_faceTab_le_subspaceL dVal 0
      (Submodule.subset_span (mem_faceTab_iff.mpr ⟨⟨hq_conv, hq_u1⟩, hq_u2⟩))
  obtain ⟨α, hα⟩ := exists_coeff_eq_of_mem_subspaceL_axis_zero hdVal hq_L
  exact ⟨α, by simpa [Submodule.coe_sum, Submodule.coe_smul_of_tower] using congrArg Subtype.val hα⟩

end DegenerateSubspaceAndMaps

/-! ### Part 2: Main Reduction Lemma (`lem:reduction`) -/

/-- **Reduction Lemma**: if `sosConvexFormCone (Fin 3) 4` is strictly
smaller than `convexFormCone (Fin 3) 4`, then there exist nonzero reals `a ≠ 0`, `b ≠ 0` and
`p ∈ faceTab a b` such that `p ∉ sosConvexFormCone (Fin 3) 4`. -/
theorem reduction_lemma
    (hneq : sosConvexFormCone (Fin 3) 4 ≠ convexFormCone (Fin 3) 4) :
    ∃ a b : ℝ, a ≠ 0 ∧ b ≠ 0 ∧
      ∃ p ∈ faceTab a b, p ∉ sosConvexFormCone (Fin 3) 4 := by
  have hle : sosConvexFormCone (Fin 3) 4 ≤ convexFormCone (Fin 3) 4 :=
    sosConvexFormCone_le_convexFormCone (σ := Fin 3) 4
  have hnot_le : ¬ convexFormCone (Fin 3) 4 ≤ sosConvexFormCone (Fin 3) 4 :=
    fun h ↦ hneq (le_antisymm hle h)
  rw [IsConcreteLE.not_le_iff_exists] at hnot_le
  obtain ⟨p0, hp0_conv, hp0_not⟩ := hnot_le
  obtain ⟨p1, hp1_conv, hp1_not, u, hu, v, hv, hp1_zero⟩ :=
    exists_boundary_zero_of_not_sosConvex hp0_conv hp0_not
  have hdep := not_smul_of_hessianForm_zero hp1_conv hp1_not hu hv hp1_zero
  let T := basisEquivOfSphere hu hv hdep
  let p2 : MvPolynomial.homogeneousSubmodule (Fin 3) ℝ 4 :=
    ⟨linearSubstOfLinearEquiv T p1.1, (isHomogeneous_linearSubstOfLinearEquiv_iff T).mpr p1.2⟩
  have hp2_conv : p2 ∈ convexFormCone (Fin 3) 4 := by
    rw [mem_convexFormCone_iff, convexOn_linearSubstOfLinearEquiv_iff]
    exact (mem_convexFormCone_iff 4 p1).mp hp1_conv
  have hp2_not : p2 ∉ sosConvexFormCone (Fin 3) 4 := by
    rw [mem_sosConvexFormCone_iff, isSOSConvex_linearSubstOfLinearEquiv_iff]; exact hp1_not
  have hp2_u1 : eval (Sum.elim (Pi.single 0 1) (Pi.single 1 1)) (hessianForm p2.1) = 0 := by
    change eval (Sum.elim (Pi.single 0 1) (Pi.single 1 1))
      (hessianForm (linearSubstOfLinearEquiv T p1.1)) = 0
    rw [eval_hessianForm_linearSubstOfLinearEquiv, basisEquivOfSphere_apply_e0,
      basisEquivOfSphere_apply_e1]
    exact hp1_zero
  have hp2_face : p2 ∈ faceU1 := ⟨hp2_conv, hp2_u1⟩
  let polyF0Sub : MvPolynomial.homogeneousSubmodule (Fin 3) ℝ 4 := ⟨polyF0, polyF0_isHomogeneous⟩
  let _ : TopologicalSpace (MvPolynomial.homogeneousSubmodule (Fin 3) ℝ 4) :=
    moduleTopology ℝ (MvPolynomial.homogeneousSubmodule (Fin 3) ℝ 4)
  obtain ⟨_, _, _⟩ := isT2TVS_moduleTopology_of_finiteDimensional
    (MvPolynomial.homogeneousSubmodule (Fin 3) ℝ 4)
  have hclosed_sos : IsClosed (sosConvexFormCone (Fin 3) 4 :
      Set (MvPolynomial.homogeneousSubmodule (Fin 3) ℝ 4)) :=
    isClosed_sosConvexFormCone_moduleTopology (σ := Fin 3) 4
  have hopen_compl : IsOpen ((sosConvexFormCone (Fin 3) 4 :
      Set (MvPolynomial.homogeneousSubmodule (Fin 3) ℝ 4))ᶜ) := hclosed_sos.isOpen_compl
  have hcont_line : Continuous (fun t : ℝ ↦ p2 + t • polyF0Sub) :=
    continuous_const.add (continuous_id.smul continuous_const)
  obtain ⟨r0, hr0, hr0_sub⟩ := Metric.isOpen_iff.mp (hopen_compl.preimage hcont_line) 0
    (by simpa using hp2_not)
  let t0 : ℝ := r0 / 2
  have ht0 : 0 < t0 := half_pos hr0
  let pHat : MvPolynomial.homogeneousSubmodule (Fin 3) ℝ 4 := p2 + t0 • polyF0Sub
  have hpHat_not : pHat ∉ sosConvexFormCone (Fin 3) 4 :=
    hr0_sub (by simp [t0, abs_of_pos hr0, hr0])
  have hpHat_face : pHat ∈ faceU1 :=
    faceU1.add_mem hp2_face (Submodule.smul_mem faceU1 ⟨t0, ht0.le⟩ polyF0_mem_faceU1)
  have hpHat_dom : ∀ x y : Fin 3 → ℝ,
      t0 * eval (Sum.elim x y) (hessianForm polyF0) ≤ eval (Sum.elim x y) (hessianForm pHat.1) :=
    fun x y ↦ by
      have hp2_nn := (convexOn_iff_forall_eval_hessianForm_nonneg p2.1).mp
        ((mem_convexFormCone_iff 4 p2).mp hp2_conv) x y
      have heq : eval (Sum.elim x y) (hessianForm pHat.1) =
          eval (Sum.elim x y) (hessianForm p2.1) +
            t0 * eval (Sum.elim x y) (hessianForm polyF0) := by
        simp [pHat, polyF0Sub, Submodule.coe_add]
      linarith
  have hcont_z : Continuous (fun z : Fin 9 → ℝ ↦ pHat + ∑ i : Fin 9, z i • monSub9 i) := by
    fun_prop
  obtain ⟨δ, hδ, hδ_sub⟩ := Metric.isOpen_iff.mp (hopen_compl.preimage hcont_z) 0
    (by simpa using hpHat_not)
  let η : ℝ := min (δ / 2) (t0 / 36)
  have hη : 0 < η := lt_min (half_pos hδ) (by positivity)
  have hη_lt_δ : η < δ := (min_le_left _ _).trans_lt (half_lt_self hδ)
  have h18η : 18 * η ≤ t0 / 2 := by linarith [min_le_right (δ / 2) (t0 / 36)]
  let p_z : (Fin 9 → ℝ) → MvPolynomial.homogeneousSubmodule (Fin 3) ℝ 4 :=
    fun z ↦ pHat + ∑ i : Fin 9, z i • monSub9 i
  have hpz_not : ∀ z : Fin 9 → ℝ, (∀ i, z i ∈ Set.Icc (-η) η) →
      p_z z ∉ sosConvexFormCone (Fin 3) 4 := fun z hz ↦ by
    refine hδ_sub ?_
    rw [Metric.mem_ball, dist_zero_right]
    refine lt_of_le_of_lt ((pi_norm_le_iff_of_nonneg hη.le).mpr fun i ↦ ?_) hη_lt_δ
    rw [Real.norm_eq_abs, abs_le]; exact hz i
  have hpz_dom : ∀ z : Fin 9 → ℝ, (∀ i, z i ∈ Set.Icc (-η) η) → ∀ x y : Fin 3 → ℝ,
      (t0 / 2) * eval (Sum.elim x y) (hessianForm polyF0) ≤
        eval (Sum.elim x y) (hessianForm (p_z z).1) := fun z hz x y ↦ by
    have hF0 := eval_hessianForm_polyF0_nonneg x y
    have hsum_eq : eval (Sum.elim x y) (hessianForm (p_z z).1) =
        eval (Sum.elim x y) (hessianForm pHat.1) +
          ∑ i : Fin 9, z i * eval (Sum.elim x y) (hessianForm (monSub9 i).1) := by
      simp only [p_z, Submodule.coe_add, Submodule.coe_sum, Submodule.coe_smul_of_tower,
        hessianForm_add, hessianForm_sum, map_add, map_sum]
      congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [hessianForm_smul, smul_eq_C_mul, map_mul, eval_C]
    have hbound : |∑ i : Fin 9, z i * eval (Sum.elim x y) (hessianForm (monSub9 i).1)| ≤
        (t0 / 2) * eval (Sum.elim x y) (hessianForm polyF0) := by
      calc |∑ i : Fin 9, z i * eval (Sum.elim x y) (hessianForm (monSub9 i).1)|
          ≤ ∑ i : Fin 9, |z i * eval (Sum.elim x y) (hessianForm (monSub9 i).1)| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _i : Fin 9, η * (2 * eval (Sum.elim x y) (hessianForm polyF0)) := by
            refine Finset.sum_le_sum fun i _ ↦ ?_; rw [abs_mul]
            exact mul_le_mul (abs_le.mpr (hz i))
              (abs_eval_hessianForm_monSub9_le i x y) (abs_nonneg _) hη.le
        _ = (18 * η) * eval (Sum.elim x y) (hessianForm polyF0) := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
        _ ≤ (t0 / 2) * eval (Sum.elim x y) (hessianForm polyF0) :=
            mul_le_mul_of_nonneg_right h18η hF0
    rw [hsum_eq]; linarith [hpHat_dom x y, abs_le.mp hbound]
  have hpz_face : ∀ z : Fin 9 → ℝ, (∀ i, z i ∈ Set.Icc (-η) η) →
      p_z z ∈ faceU1 := fun z hz ↦ by
    rw [mem_faceU1_iff, mem_convexFormCone_iff]
    refine ⟨(convexOn_iff_forall_eval_hessianForm_nonneg _).mpr fun x y ↦ ?_, ?_⟩
    · exact le_trans (mul_nonneg (by positivity) (eval_hessianForm_polyF0_nonneg x y))
        (hpz_dom z hz x y)
    · simp only [p_z, Submodule.coe_add, Submodule.coe_sum, Submodule.coe_smul_of_tower,
        hessianForm_add, hessianForm_sum, map_add, map_sum, hpHat_face.2, zero_add]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      rw [hessianForm_smul, smul_eq_C_mul, map_mul, eval_C, monSub9_eval_u1, mul_zero]
  let e2 : Fin 3 → ℝ := Pi.single 2 1
  have he2_sph : e2 ∈ sphere2 := e2_mem_sphere2
  let M_top : ℝ := eval (Sum.elim e2 e2) (hessianForm pHat.1) +
      18 * η * eval (Sum.elim e2 e2) (hessianForm polyF0)
  let r : ℝ := min (1 / 2) (Real.sqrt (t0 / (16 * (M_top / 12 + 1))))
  have hM_nonneg : 0 ≤ M_top :=
    add_nonneg ((convexOn_iff_forall_eval_hessianForm_nonneg _).mp
      ((mem_convexFormCone_iff 4 _).mp hpHat_face.1) e2 e2)
      (mul_nonneg (by positivity) (eval_hessianForm_polyF0_nonneg e2 e2))
  have hr_pos : 0 < r := lt_min (by norm_num) (Real.sqrt_pos.mpr (by positivity))
  have hr_le_half : r ≤ 1 / 2 := min_le_left _ _
  have hr_sq_le : r ^ 2 ≤ t0 / (16 * (M_top / 12 + 1)) := by
    calc r ^ 2 ≤ Real.sqrt (t0 / (16 * (M_top / 12 + 1))) ^ 2 :=
          pow_le_pow_left₀ hr_pos.le (min_le_right _ _) 2
      _ = t0 / (16 * (M_top / 12 + 1)) := Real.sq_sqrt (by positivity)
  have hr_budget : 4 * r ^ 2 * (M_top / 12 + 1) ≤ t0 / 4 := by
    have hden : 0 < 16 * (M_top / 12 + 1) := by positivity
    nlinarith [mul_le_mul_of_nonneg_right hr_sq_le hden.le,
      show t0 / (16 * (M_top / 12 + 1)) * (16 * (M_top / 12 + 1)) = t0 by field_simp]
  have hpz_le : ∀ z : Fin 9 → ℝ, (∀ i, z i ∈ Set.Icc (-η) η) →
      eval (Sum.elim e2 e2) (hessianForm (p_z z).1) ≤ M_top := fun z hz ↦ by
    have hsum_eq : eval (Sum.elim e2 e2) (hessianForm (p_z z).1) =
        eval (Sum.elim e2 e2) (hessianForm pHat.1) +
          ∑ i : Fin 9, z i * eval (Sum.elim e2 e2) (hessianForm (monSub9 i).1) := by
      simp only [p_z, Submodule.coe_add, Submodule.coe_sum, Submodule.coe_smul_of_tower,
        hessianForm_add, hessianForm_sum, map_add, map_sum]
      congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [hessianForm_smul, smul_eq_C_mul, map_mul, eval_C]
    have hsum_bd : ∑ i : Fin 9, z i * eval (Sum.elim e2 e2) (hessianForm (monSub9 i).1) ≤
        18 * η * eval (Sum.elim e2 e2) (hessianForm polyF0) := by
      calc ∑ i : Fin 9, z i * eval (Sum.elim e2 e2) (hessianForm (monSub9 i).1)
          ≤ ∑ i : Fin 9, |z i * eval (Sum.elim e2 e2) (hessianForm (monSub9 i).1)| :=
            Finset.sum_le_sum fun i _ ↦ le_abs_self _
        _ ≤ ∑ _i : Fin 9, η * (2 * eval (Sum.elim e2 e2) (hessianForm polyF0)) := by
            refine Finset.sum_le_sum fun i _ ↦ ?_; rw [abs_mul]
            exact mul_le_mul (abs_le.mpr (hz i))
              (abs_eval_hessianForm_monSub9_le i e2 e2) (abs_nonneg _) hη.le
        _ = 18 * η * eval (Sum.elim e2 e2) (hessianForm polyF0) := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
    rw [hsum_eq]; dsimp only [M_top]; linarith
  let Sz : (Fin 9 → ℝ) → Set ℝ :=
    fun z ↦ {t : ℝ | 0 ≤ t ∧ p_z z - t • qSub24 ∈ convexFormCone (Fin 3) 4}
  let eps : (Fin 9 → ℝ) → ℝ := fun z ↦ sSup (Sz z)
  let gBar : (Fin 9 → ℝ) → MvPolynomial.homogeneousSubmodule (Fin 3) ℝ 4 :=
    fun z ↦ p_z z - eps z • qSub24
  have hgBar_prop : ∀ z : Fin 9 → ℝ, (∀ i, z i ∈ Set.Icc (-η) η) →
      gBar z ∈ faceU1 ∧ gBar z ∉ sosConvexFormCone (Fin 3) 4 ∧
      ∃ c d : Fin 3 → ℝ, c ∈ sphere2 ∧ d ∈ sphere2 ∧ c 2 ≠ 0 ∧ d 2 ≠ 0 ∧
        eval (Sum.elim c d) (hessianForm (gBar z).1) = 0 := fun z hz ↦
    boundary_push_exists_zero ht0 p_z hpz_not hpz_dom hpz_face
      e2 rfl he2_sph M_top r hr_pos hr_le_half hr_budget hpz_le Sz (fun _ ↦ rfl) z hz
  by_cases hgen : ∃ z : Fin 9 → ℝ, (∀ i, z i ∈ Set.Icc (-η) η) ∧ ∃ c d : Fin 3 → ℝ,
      c ∈ sphere2 ∧ d ∈ sphere2 ∧ c 2 ≠ 0 ∧ d 2 ≠ 0 ∧
      eval (Sum.elim c d) (hessianForm (gBar z).1) = 0 ∧
      c 0 / c 2 ≠ d 0 / d 2 ∧ c 1 / c 2 ≠ d 1 / d 2
  · obtain ⟨z, hz, c, d, hc_sph, hd_sph, hc2, hd2, hcd_zero, h0, h1⟩ := hgen
    let hg := hgBar_prop z hz
    let u₀ : ℝ := c 0 / c 2; let u₁ : ℝ := c 1 / c 2
    let a : ℝ := d 0 / d 2 - u₀; let b : ℝ := d 1 / d 2 - u₁
    have ha : a ≠ 0 := sub_ne_zero.mpr h0.symm
    have hb : b ≠ 0 := sub_ne_zero.mpr h1.symm
    let S := shiftEquiv u₀ u₁
    let pFinal : MvPolynomial.homogeneousSubmodule (Fin 3) ℝ 4 :=
      ⟨linearSubstOfLinearEquiv S (gBar z).1,
        (isHomogeneous_linearSubstOfLinearEquiv_iff S).mpr (gBar z).2⟩
    have hpFinal_conv : pFinal ∈ convexFormCone (Fin 3) 4 := by
      rw [mem_convexFormCone_iff, convexOn_linearSubstOfLinearEquiv_iff]
      exact (mem_convexFormCone_iff 4 _).mp hg.1.1
    have hpFinal_not : pFinal ∉ sosConvexFormCone (Fin 3) 4 := by
      rw [mem_sosConvexFormCone_iff, isSOSConvex_linearSubstOfLinearEquiv_iff]; exact hg.2.1
    have hpFinal_u1 : eval (Sum.elim (Pi.single 0 1) (Pi.single 1 1))
        (hessianForm pFinal.1) = 0 := by
      change eval (Sum.elim (Pi.single 0 1) (Pi.single 1 1))
        (hessianForm (linearSubstOfLinearEquiv S (gBar z).1)) = 0
      rw [eval_hessianForm_linearSubstOfLinearEquiv, shiftEquiv_apply_e0, shiftEquiv_apply_e1]
      exact hg.1.2
    have hpFinal_u2 : eval (Sum.elim (Pi.single 2 1) ![a, b, 1]) (hessianForm pFinal.1) = 0 := by
      change eval (Sum.elim (Pi.single 2 1) ![a, b, 1])
        (hessianForm (linearSubstOfLinearEquiv S (gBar z).1)) = 0
      rw [eval_hessianForm_linearSubstOfLinearEquiv, shiftEquiv_apply_e2, shiftEquiv_apply_pt]
      have hsc : ![u₀, u₁, 1] = (c 2)⁻¹ • c := by
        ext i; fin_cases i <;> simp [u₀, u₁, smul_eq_mul, inv_mul_eq_div, div_self hc2]
      have hsd : ![a + u₀, b + u₁, 1] = (d 2)⁻¹ • d := by
        ext i; fin_cases i <;> simp [a, b, smul_eq_mul, inv_mul_eq_div, div_self hd2]
      have hbih : IsBihomogeneous 2 2 (hessianForm (gBar z).1) :=
        isBihomogeneous_hessianForm_of_isHomogeneous (by norm_num) (gBar z).2
      rw [hsc, hsd, hbih.eval_smul, hcd_zero, mul_zero]
    exact ⟨a, b, ha, hb, pFinal, mem_faceTab_iff.mpr ⟨⟨hpFinal_conv, hpFinal_u1⟩, hpFinal_u2⟩,
      hpFinal_not⟩
  · push Not at hgen
    let cHat : Fin 9 → ℝ := fun i ↦ pHat.1.coeff (exp9 i)
    let Box : Set (Fin 9 → ℝ) := Set.Icc (fun i ↦ cHat i - η) (fun i ↦ cHat i + η)
    have hBox_sub : Box ⊆ Set.range (degenParam 0 1) ∪ Set.range (degenParam 1 0) := by
      intro y hy
      let z : Fin 9 → ℝ := fun i ↦ y i - cHat i
      have hz : ∀ i, z i ∈ Set.Icc (-η) η := fun i ↦ by
        have hlo := hy.1 i; have hhi := hy.2 i; dsimp only [z]; constructor <;> linarith
      obtain ⟨hg_face, hg_not, c, d, hc_sph, hd_sph, hc2, hd2, hcd_zero⟩ := hgBar_prop z hz
      have hdep_cd := not_smul_of_hessianForm_zero hg_face.1 hg_not hc_sph hd_sph hcd_zero
      have hdeg_cd := hgen z hz c d hc_sph hd_sph hc2 hd2 hcd_zero
      have hcoeff_y : ∀ i : Fin 9, (gBar z).1.coeff (exp9 i) = y i := fun i ↦ by
        have hg_coe : (gBar z).1 =
            pHat.1 + ∑ j : Fin 9, z j • (monSub9 j).1 - eps z • qSub24.1 := by
          simp [gBar, p_z]
        rw [hg_coe, AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply,
          AddMonoidAlgebra.coeff_add, Finsupp.add_apply, coeff_sum]
        have hq0 : (eps z • qSub24.1).coeff (exp9 i) = 0 := by
          rw [coeff_smul, smul_eq_mul, qSub24_coe, coeff_monomial,
            ite_eq_right (fun h ↦ absurd h.symm (exp9_ne_exp004 i)), mul_zero]
        have hsum : ∑ j : Fin 9, (z j • (monSub9 j).1).coeff (exp9 i) = z i := by
          have hterm : ∀ j : Fin 9, (z j • (monSub9 j).1).coeff (exp9 i) =
              if j = i then z j else 0 := fun j ↦ by
            rw [coeff_smul, smul_eq_mul, monSub9_coe, coeff_monomial]
            by_cases hji : j = i
            · subst hji; simp
            · rw [ite_eq_right (fun h ↦ absurd (exp9_inj h) hji),
                ite_eq_right (fun h ↦ absurd h hji), mul_zero]
          simp_rw [hterm]; simp
        rw [hq0, sub_zero, hsum]; dsimp only [cHat, z]
        change pHat.1.coeff (exp9 i) + (y i - pHat.1.coeff (exp9 i)) = y i; ring
      let u₀ : ℝ := c 0 / c 2; let u₁ : ℝ := c 1 / c 2
      have hnot_both : ¬ (c 0 / c 2 = d 0 / d 2 ∧ c 1 / c 2 = d 1 / d 2) := by
        rintro ⟨h0, h1⟩
        refine hdep_cd (d 2 / c 2) (funext fun i ↦ ?_)
        have hc0 : d 0 = (d 2 / c 2) * c 0 := by
          calc d 0 = (d 0 / d 2) * d 2 := (div_mul_cancel₀ _ hd2).symm
            _ = (c 0 / c 2) * d 2 := by rw [← h0]
            _ = (d 2 / c 2) * c 0 := by ring
        have hc1 : d 1 = (d 2 / c 2) * c 1 := by
          calc d 1 = (d 1 / d 2) * d 2 := (div_mul_cancel₀ _ hd2).symm
            _ = (c 1 / c 2) * d 2 := by rw [← h1]
            _ = (d 2 / c 2) * c 1 := by ring
        fin_cases i <;> simp [hc0, hc1, div_mul_cancel₀ _ hc2]
      have hsc : ![u₀, u₁, 1] = (c 2)⁻¹ • c := by
        ext i; fin_cases i <;> simp [u₀, u₁, smul_eq_mul, inv_mul_eq_div, div_self hc2]
      have hbih : IsBihomogeneous 2 2 (hessianForm (gBar z).1) :=
        isBihomogeneous_hessianForm_of_isHomogeneous (by norm_num) (gBar z).2
      have he01 : (Pi.single 0 (1 : ℝ) : Fin 3 → ℝ) ≠ Pi.single 1 1 := fun h ↦ by
        have h00 := congrArg (fun f : Fin 3 → ℝ ↦ f (0 : Fin 3)) h
        simp at h00
      by_cases h0 : c 0 / c 2 = d 0 / d 2
      · right
        have h1 : c 1 / c 2 ≠ d 1 / d 2 := fun h ↦ hnot_both ⟨h0, h⟩
        let b : ℝ := d 1 / d 2 - u₁
        have hb : b ≠ 0 := sub_ne_zero.mpr h1.symm
        let swap01 : (Fin 3 → ℝ) ≃ₗ[ℝ] (Fin 3 → ℝ) :=
          LinearEquiv.funCongrLeft ℝ ℝ (Equiv.swap (0 : Fin 3) 1)
        let S2 := swap01.trans (shiftEquiv u₀ u₁)
        have hsw2 : Equiv.swap (0 : Fin 3) 1 2 = 2 := by decide
        have hS2_e0 : S2 (Pi.single 0 1) = Pi.single 1 1 := by
          have hs : swap01 (Pi.single 0 (1 : ℝ)) = Pi.single 1 1 := by
            ext i; fin_cases i <;> simp [swap01, hsw2]
          change shiftEquiv u₀ u₁ (swap01 (Pi.single 0 (1 : ℝ))) = Pi.single 1 1
          rw [hs, shiftEquiv_apply_e1]
        have hS2_e1 : S2 (Pi.single 1 1) = Pi.single 0 1 := by
          have hs : swap01 (Pi.single 1 (1 : ℝ)) = Pi.single 0 1 := by
            ext i; fin_cases i <;> simp [swap01, hsw2]
          change shiftEquiv u₀ u₁ (swap01 (Pi.single 1 (1 : ℝ))) = Pi.single 0 1
          rw [hs, shiftEquiv_apply_e0]
        have hS2_e2 : S2 (Pi.single 2 1) = (c 2)⁻¹ • c := by
          have hs : swap01 (Pi.single 2 (1 : ℝ)) = Pi.single 2 1 := by
            ext i; fin_cases i <;> simp [swap01, hsw2]
          change shiftEquiv u₀ u₁ (swap01 (Pi.single 2 (1 : ℝ))) = (c 2)⁻¹ • c
          rw [hs, shiftEquiv_apply_e2, hsc]
        have hS2_b : S2 ![b, 0, 1] = (d 2)⁻¹ • d := by
          have hsb : swap01 ![b, 0, 1] = ![0, b, 1] := by
            ext i; fin_cases i <;> simp [swap01, hsw2]
          change shiftEquiv u₀ u₁ (swap01 ![b, 0, 1]) = (d 2)⁻¹ • d
          rw [hsb, shiftEquiv_apply_pt]
          ext i; fin_cases i <;> simp [b, u₀, h0, smul_eq_mul, inv_mul_eq_div, div_self hd2]
        obtain ⟨α, hα⟩ := pull_axis_zero (gBar z) S2 b hb hg_face (Or.inr hS2_e0) (Or.inr hS2_e1)
          (by rw [hS2_e0, hS2_e1]; exact he01.symm)
          (by rw [hS2_e2, hS2_b, hbih.eval_smul, hcd_zero, mul_zero])
        have hg_eq :
            (gBar z).1 = degFourAxisPoly 1 0 u₁ u₀ b (α 0) (α 1) (α 2) (α 3) (α 4) := by
          have h1' : (gBar z).1 =
              linearSubstOfLinearEquiv S2.symm (linearSubstOfLinearEquiv S2 (gBar z).1) := by
            rw [← linearSubstOfLinearEquiv_symm, AlgEquiv.symm_apply_apply]
          rw [h1', hα]; exact linearSubst_swapShiftEquiv_axisZero u₀ u₁ b α
        refine ⟨![u₁, u₀, b, α 0, α 1, α 2, α 3, α 4], funext fun i ↦ ?_⟩
        simp [degenParam, ← hg_eq, hcoeff_y]
      · left
        have h1 : c 1 / c 2 = d 1 / d 2 := hdeg_cd h0
        let a : ℝ := d 0 / d 2 - u₀
        have ha : a ≠ 0 := sub_ne_zero.mpr (Ne.symm h0)
        let S := shiftEquiv u₀ u₁
        have hS_a : S ![a, 0, 1] = (d 2)⁻¹ • d := by
          rw [shiftEquiv_apply_pt]
          ext i; fin_cases i <;> simp [a, u₁, h1, smul_eq_mul, inv_mul_eq_div, div_self hd2]
        obtain ⟨α, hα⟩ := pull_axis_zero (gBar z) S a ha hg_face
          (Or.inl (shiftEquiv_apply_e0 u₀ u₁)) (Or.inl (shiftEquiv_apply_e1 u₀ u₁))
          (by rw [shiftEquiv_apply_e0, shiftEquiv_apply_e1]; exact he01)
          (by rw [shiftEquiv_apply_e2, hsc, hS_a, hbih.eval_smul, hcd_zero, mul_zero])
        have hg_eq :
            (gBar z).1 = degFourAxisPoly 0 1 u₀ u₁ a (α 0) (α 1) (α 2) (α 3) (α 4) := by
          have h1' : (gBar z).1 =
              linearSubstOfLinearEquiv S.symm (linearSubstOfLinearEquiv S (gBar z).1) := by
            rw [← linearSubstOfLinearEquiv_symm, AlgEquiv.symm_apply_apply]
          rw [h1', hα]; exact linearSubst_shiftEquiv_axisZero u₀ u₁ a α
        refine ⟨![u₀, u₁, a, α 0, α 1, α 2, α 3, α 4], funext fun i ↦ ?_⟩
        simp [degenParam, ← hg_eq, hcoeff_y]
    have hlt9 : (Module.finrank ℝ (Fin 8 → ℝ) : ℝ) < (Fintype.card (Fin 9) : ℝ) := by
      simp only [Module.finrank_fin_fun, Fintype.card_fin]; norm_num
    have hμ1 : μH[(Fintype.card (Fin 9) : ℝ)] (Set.range (degenParam 0 1)) = 0 :=
      hausdorffMeasure_range_eq_zero_of_finrank_lt (contDiff_degenParam 0 1) hlt9
    have hμ2 : μH[(Fintype.card (Fin 9) : ℝ)] (Set.range (degenParam 1 0)) = 0 :=
      hausdorffMeasure_range_eq_zero_of_finrank_lt (contDiff_degenParam 1 0) hlt9
    rw [hausdorffMeasure_pi_real] at hμ1 hμ2
    have hvol0 : volume Box = 0 := measure_mono_null hBox_sub (measure_union_null hμ1 hμ2)
    have hvol_box : volume Box = (ENNReal.ofReal (2 * η)) ^ 9 := by
      rw [show Box = Set.Icc (fun i ↦ cHat i - η) (fun i ↦ cHat i + η) from rfl,
        Real.volume_Icc_pi]
      simp only [show ∀ i : Fin 9, (cHat i + η) - (cHat i - η) = 2 * η by intro i; ring,
        Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    have hvol_pos : (ENNReal.ofReal (2 * η)) ^ 9 ≠ 0 :=
      pow_ne_zero 9 (ENNReal.ofReal_pos.mpr (mul_pos two_pos hη)).ne'
    exact absurd (hvol_box.symm.trans hvol0) hvol_pos

end Papers.arxiv_2404_14440
