module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sumandeep Kaur, Surender Kumar, László
   Remete, "On the index of power compositional polynomials", arXiv:2404.17351,
   https://arxiv.org/abs/2404.17351, DOI: https://doi.org/10.1016/j.ffa.2025.102642. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_17351.SplittingFamilies

import PaperLib.RingTheory.AdjoinRoot.Uchida
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Order.Ring.Pow
import Mathlib.Algebra.Polynomial.Eval.Irreducible
import Mathlib.Algebra.Polynomial.SpecificDegree
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Basic.Complex.Basic
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.NumberTheory.NumberField.Units.Basic
import Mathlib.RingTheory.Norm.Basic
import Mathlib.RingTheory.Norm.Transitivity
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.RingTheory.Polynomial.Resultant.Basic
import Mathlib.Tactic.ComputeDegree
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum.Prime
import TauCeti.FieldTheory.Kummer.Capelli
import TauCeti.FieldTheory.RealClosure.IVT

/-!
# Simplest Cubic Power-Compositional Polynomial Families

This module formalizes the monogenicity characterization for power compositions of the simplest
cubic polynomials `f(X) = X ^ 3 - m X ^ 2 - (m + 3) X - 1` (Proposition `\label{hi}`) together
with Capelli and real-root-norm irreducibility, modular splitting, a non-vacuity witness, and
the `k = 13, m = 71` counterexample remark of Section 4 of Sumandeep Kaur, Surender Kumar, and
László Remete, *On the index of power compositional polynomials* (`arXiv:2404.17351`, DOI
`10.1016/j.ffa.2025.102642`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2404_17351.simplestCubic`, `simplestCubic_def`, `simplestCubic_monic`,
  `simplestCubic_natDegree`, `simplestCubic_eval_zero`, `simplestCubic_eval_neg_one`,
  `simplestCubic_discr`: the simplest cubic polynomial `X ^ 3 - C m * X ^ 2 - C (m + 3) * X - 1`
  and its basic invariants.
* `Papers.arxiv_2404_17351.irreducible_simplestCubic_map_rat`,
  `Papers.arxiv_2404_17351.irreducible_simplestCubic_comp_X_pow`: irreducibility over `ℚ` of
  `simplestCubic m` and `(simplestCubic m).comp (X ^ k)` for all `m : ℤ` and `0 < k`.
* `Papers.arxiv_2404_17351.splits_simplestCubic_map_zmod_of_not_irreducible`: whenever
  `simplestCubic m` is reducible modulo a prime `p`, it splits completely over `ZMod p`.
* `Papers.arxiv_2404_17351.isMonogenic_simplestCubic_comp_X_pow_iff`: Proposition `\label{hi}`
  for `0 < k` when `simplestCubic m` is reducible modulo every odd prime `p ∣ k`.
* `Papers.arxiv_2404_17351.isMonogenic_simplestCubic_zero_comp_three`: non-vacuity witness
  `((simplestCubic 0).comp (X ^ 3)).IsMonogenic`.
* `Papers.arxiv_2404_17351.simplestCubic_irreducible_mod_13_of_modEq_six`,
  `simplestCubic_71_irreducible_mod_13`, `simplestCubic_71_isMonogenic`,
  `simplestCubic_71_cond_ii_13`, `dvd_intIndex_simplestCubic_71_comp_13`,
  `not_isMonogenic_simplestCubic_71_comp_13`: formal verification of the `k = 13, m = 71` remark
  showing that modular reducibility at odd prime divisors cannot be dropped.

## Source correspondence

* `main.tex` (`arXiv:2404.17351`), Section 4:
  - Simplest cubic definition (line 812): `simplestCubic`, `simplestCubic_def`;
  - Irreducibility of `f(X ^ k)` (line 822): `irreducible_simplestCubic_comp_X_pow`;
  - Modular splitting (line 823): `splits_simplestCubic_map_zmod_of_not_irreducible`;
  - Proposition `\label{hi}` (lines 814–830): `isMonogenic_simplestCubic_comp_X_pow_iff`;
  - Remark (lines 832–835): `simplestCubic_irreducible_mod_13_of_modEq_six`,
    `simplestCubic_71_irreducible_mod_13`, `simplestCubic_71_isMonogenic`,
    `simplestCubic_71_cond_ii_13`, `dvd_intIndex_simplestCubic_71_comp_13`,
    `not_isMonogenic_simplestCubic_71_comp_13`.

## Formalization Notes

None in the results covered by this module.
-/

public section

namespace Papers.arxiv_2404_17351

open Polynomial
open PaperLib.Polynomial
open scoped NumberField

/-! ### 1. Simplest cubic polynomials and basic invariants -/

section SimplestCubicDefs

/-- The simplest cubic polynomial `X ^ 3 - m X ^ 2 - (m + 3) X - 1` over `ℤ`. -/
noncomputable def simplestCubic (m : ℤ) : ℤ[X] :=
  X ^ 3 - C m * X ^ 2 - C (m + 3) * X - 1

/-- Definitional unfolding of `simplestCubic`. -/
theorem simplestCubic_def (m : ℤ) :
    simplestCubic m = X ^ 3 - C m * X ^ 2 - C (m + 3) * X - 1 := by rw [simplestCubic]

/-- Every simplest cubic polynomial is monic. -/
@[simp]
theorem simplestCubic_monic (m : ℤ) : (simplestCubic m).Monic := by
  have hdeg : (C m * X ^ 2 + C (m + 3) * X + 1 : ℤ[X]).degree < (3 : ℕ) := by compute_degree!
  rw [simplestCubic_def, show X ^ 3 - C m * X ^ 2 - C (m + 3) * X - 1 =
    X ^ 3 - (C m * X ^ 2 + C (m + 3) * X + 1) by ring]
  exact monic_X_pow_sub hdeg

/-- Every simplest cubic polynomial has natural degree `3`. -/
@[simp]
theorem simplestCubic_natDegree (m : ℤ) : (simplestCubic m).natDegree = 3 := by
  rw [simplestCubic_def]
  compute_degree!

/-- Evaluating `simplestCubic m` at `0` gives `-1`. -/
@[simp]
theorem simplestCubic_eval_zero (m : ℤ) : (simplestCubic m).eval 0 = -1 := by
  simp [simplestCubic_def]

/-- Evaluating `simplestCubic m` at `-1` gives `1`. -/
@[simp]
theorem simplestCubic_eval_neg_one (m : ℤ) : (simplestCubic m).eval (-1) = 1 := by
  simp [simplestCubic_def]
  ring

/-- The discriminant of `simplestCubic m` equals `(m ^ 2 + 3 * m + 9) ^ 2`. -/
theorem simplestCubic_discr (m : ℤ) : (simplestCubic m).discr = (m ^ 2 + 3 * m + 9) ^ 2 := by
  have hdeg : (simplestCubic m).degree = 3 := by
    rw [degree_eq_natDegree (simplestCubic_monic m).ne_zero, simplestCubic_natDegree]
    rfl
  rw [discr_of_degree_eq_three hdeg, simplestCubic_def]
  have hc0 : (X ^ 3 - C m * X ^ 2 - C (m + 3) * X - 1 : ℤ[X]).coeff 0 = -1 := by
    simp only [coeff_sub, coeff_X_pow, coeff_C_mul, coeff_X, coeff_one]
    simp
  have hc1 : (X ^ 3 - C m * X ^ 2 - C (m + 3) * X - 1 : ℤ[X]).coeff 1 = -(m + 3) := by
    simp only [coeff_sub, coeff_X_pow, coeff_C_mul, coeff_X, coeff_one]
    simp
  have hc2 : (X ^ 3 - C m * X ^ 2 - C (m + 3) * X - 1 : ℤ[X]).coeff 2 = -m := by
    simp only [coeff_sub, coeff_X_pow, coeff_C_mul, coeff_X, coeff_one]
    simp
  have hc3 : (X ^ 3 - C m * X ^ 2 - C (m + 3) * X - 1 : ℤ[X]).coeff 3 = 1 := by
    simp only [coeff_sub, coeff_X_pow, coeff_C_mul, coeff_X, coeff_one]
    simp
  rw [hc0, hc1, hc2, hc3]
  ring

end SimplestCubicDefs

/-! ### 2. Irreducibility of `simplestCubic m` and `(simplestCubic m)(X ^ k)` -/

section Irreducibility

private lemma irreducible_simplestCubic_mod_two (m : ℤ) :
    Irreducible ((simplestCubic m).map (Int.castRingHom (ZMod 2))) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let π := Int.castRingHom (ZMod 2)
  have hdeg2 : ((simplestCubic m).map π).natDegree = 3 := by
    rw [(simplestCubic_monic m).natDegree_map, simplestCubic_natDegree]
  refine Polynomial.irreducible_of_degree_le_three_of_not_isRoot (by rw [hdeg2]; decide)
    fun x hx ↦ ?_
  rw [IsRoot.def, eval_map] at hx
  simp only [simplestCubic_def, eval₂_sub, eval₂_pow, eval₂_X, eval₂_mul, eval₂_C,
    eval₂_one] at hx
  have h2z : (2 : ZMod 2) = 0 := rfl
  have hx01 : x = 0 ∨ x = 1 := by fin_cases x <;> [left; right] <;> rfl
  rcases hx01 with rfl | rfl
  · rw [zero_pow (by decide), zero_pow (by decide), mul_zero, mul_zero,
      sub_zero, sub_zero, zero_sub, neg_eq_zero] at hx
    exact one_ne_zero hx
  · simp only [one_pow, mul_one, Int.coe_castRingHom, Int.cast_add, Int.cast_ofNat] at hx
    have : (1 : ZMod 2) = 0 := by
      linear_combination -hx - ((m : ZMod 2) + 1) * h2z
    exact one_ne_zero this

/-- Every simplest cubic polynomial `simplestCubic m` is irreducible over `ℚ` (via reduction
modulo `2`). -/
theorem irreducible_simplestCubic_map_rat (m : ℤ) :
    Irreducible ((simplestCubic m).map (algebraMap ℤ ℚ)) :=
  (simplestCubic_monic m).irreducible_iff_irreducible_map_fraction_map.mp
    ((simplestCubic_monic m).irreducible_of_irreducible_map (Int.castRingHom (ZMod 2)) _
      (irreducible_simplestCubic_mod_two m))

private lemma eval_simplestCubic_real_pos_large (m : ℤ) :
    0 < ((simplestCubic m).map (algebraMap ℤ ℝ)).eval (|(m : ℝ)| + 4) := by
  set M : ℝ := |(m : ℝ)| + 4
  have hM : 4 ≤ M := by
    have h0 : 0 ≤ |(m : ℝ)| := abs_nonneg _
    linarith
  have hm_le : (m : ℝ) ≤ M - 4 := by
    have h1 : (m : ℝ) ≤ |(m : ℝ)| := le_abs_self _
    linarith
  have hev : ((simplestCubic m).map (algebraMap ℤ ℝ)).eval M =
      M ^ 3 - (m : ℝ) * M ^ 2 - ((m : ℝ) + 3) * M - 1 := by
    simp [simplestCubic_def]
  rw [hev]
  have h1 : (m : ℝ) * M ^ 2 ≤ (M - 4) * M ^ 2 := mul_le_mul_of_nonneg_right hm_le (sq_nonneg M)
  have h2 : ((m : ℝ) + 3) * M ≤ (M - 1) * M := by
    refine mul_le_mul_of_nonneg_right (by linarith) (by linarith)
  nlinarith

private lemma exists_three_roots_simplestCubic_real (m : ℤ) :
    ∃ r₁ r₂ r₃ : ℝ, r₁ < -1 ∧ -1 < r₂ ∧ r₂ < 0 ∧ 0 < r₃ ∧
      r₂ = -1 / (r₃ + 1) ∧ r₁ = -(r₃ + 1) / r₃ ∧
      ((simplestCubic m).map (algebraMap ℤ ℝ)).eval r₁ = 0 ∧
      ((simplestCubic m).map (algebraMap ℤ ℝ)).eval r₂ = 0 ∧
      ((simplestCubic m).map (algebraMap ℤ ℝ)).eval r₃ = 0 := by
  set g : ℝ[X] := (simplestCubic m).map (algebraMap ℤ ℝ)
  have hg0 : g.eval 0 < 0 := by
    have h : g.eval 0 = -1 := by simp [g, simplestCubic_def]
    linarith
  have hgM : 0 < g.eval (|(m : ℝ)| + 4) := eval_simplestCubic_real_pos_large m
  have hM_pos : (0 : ℝ) < |(m : ℝ)| + 4 := by
    have := abs_nonneg (m : ℝ)
    linarith
  obtain ⟨r₃, hr₃_mem, hr₃_root⟩ := g.exists_root_Ioo hM_pos hg0 hgM
  have hr₃_pos : 0 < r₃ := hr₃_mem.1
  have hr₃_one_pos : 0 < r₃ + 1 := by linarith
  let r₂ : ℝ := -1 / (r₃ + 1)
  let r₁ : ℝ := -(r₃ + 1) / r₃
  have hg_eval : ∀ x : ℝ, g.eval x = x ^ 3 - (m : ℝ) * x ^ 2 - ((m : ℝ) + 3) * x - 1 := by
    intro x
    simp [g, simplestCubic_def]
  have hr₃_eq : r₃ ^ 3 - (m : ℝ) * r₃ ^ 2 - ((m : ℝ) + 3) * r₃ - 1 = 0 := by
    rwa [← hg_eval]
  have hr₂_root : g.eval r₂ = 0 := by
    rw [hg_eval]
    dsimp only [r₂]
    field_simp
    linear_combination -hr₃_eq
  have hr₁_root : g.eval r₁ = 0 := by
    rw [hg_eval]
    dsimp only [r₁]
    field_simp
    linear_combination hr₃_eq
  refine ⟨r₁, r₂, r₃, ?_, ?_, ?_, hr₃_pos, rfl, rfl, hr₁_root, hr₂_root, hr₃_root⟩
  · dsimp only [r₁]
    rw [div_lt_iff₀ hr₃_pos]
    linarith
  · dsimp only [r₂]
    rw [lt_div_iff₀ hr₃_one_pos]
    linarith
  · dsimp only [r₂]
    exact div_neg_of_neg_of_pos (by norm_num) hr₃_one_pos

private lemma monic_cubic_eq_prod_three_roots {K : Type*} [Field K] {f : K[X]}
    (hf : f.Monic) (hdeg : f.natDegree = 3) {r₁ r₂ r₃ : K}
    (h12 : r₁ ≠ r₂) (h13 : r₁ ≠ r₃) (h23 : r₂ ≠ r₃)
    (hr₁ : f.eval r₁ = 0) (hr₂ : f.eval r₂ = 0) (hr₃ : f.eval r₃ = 0) :
    f = (X - C r₁) * (X - C r₂) * (X - C r₃) := by
  have hcop : ∀ {a b : K}, a ≠ b → IsCoprime (X - C a) (X - C b) := fun {a b} hab ↦
    (irreducible_X_sub_C a).coprime_iff_not_dvd.mpr fun hdvd ↦ by
      have ha0 : (X - C a).eval a = 0 := by simp
      have := eval_eq_zero_of_dvd_of_eval_eq_zero hdvd ha0
      simp only [eval_sub, eval_X, eval_C, sub_eq_zero] at this
      exact hab this
  have hdvd12 : (X - C r₁) * (X - C r₂) ∣ f :=
    (hcop h12).mul_dvd (dvd_iff_isRoot.mpr hr₁) (dvd_iff_isRoot.mpr hr₂)
  have hdvd123 : (X - C r₁) * (X - C r₂) * (X - C r₃) ∣ f :=
    ((hcop h13).mul_left (hcop h23)).mul_dvd hdvd12 (dvd_iff_isRoot.mpr hr₃)
  have hmonP : ((X - C r₁) * (X - C r₂) * (X - C r₃)).Monic :=
    ((monic_X_sub_C r₁).mul (monic_X_sub_C r₂)).mul (monic_X_sub_C r₃)
  have hdegP_eq : ((X - C r₁) * (X - C r₂) * (X - C r₃)).natDegree = 3 := by compute_degree!
  exact Polynomial.eq_of_monic_of_dvd_of_natDegree_le hmonP hf hdvd123 (by rw [hdeg, hdegP_eq])

private lemma norm_adjoinRoot_simplestCubic_eq_prod_real (m : ℤ)
    [Fact (Irreducible ((simplestCubic m).map (algebraMap ℤ ℚ)))]
    {r₁ r₂ r₃ : ℝ} (h12 : r₁ < r₂) (h23 : r₂ < r₃)
    (hr₁ : ((simplestCubic m).map (algebraMap ℤ ℝ)).eval r₁ = 0)
    (hr₂ : ((simplestCubic m).map (algebraMap ℤ ℝ)).eval r₂ = 0)
    (hr₃ : ((simplestCubic m).map (algebraMap ℤ ℝ)).eval r₃ = 0)
    {σ₁ σ₂ σ₃ : AdjoinRoot ((simplestCubic m).map (algebraMap ℤ ℚ)) →+* ℝ}
    (hσ₁ : σ₁ (AdjoinRoot.root ((simplestCubic m).map (algebraMap ℤ ℚ))) = r₁)
    (hσ₂ : σ₂ (AdjoinRoot.root ((simplestCubic m).map (algebraMap ℤ ℚ))) = r₂)
    (hσ₃ : σ₃ (AdjoinRoot.root ((simplestCubic m).map (algebraMap ℤ ℚ))) = r₃)
    (x : AdjoinRoot ((simplestCubic m).map (algebraMap ℤ ℚ))) :
    ((Algebra.norm ℚ x : ℚ) : ℝ) = σ₁ x * σ₂ x * σ₃ x := by
  classical
  let fQ : ℚ[X] := (simplestCubic m).map (algebraMap ℤ ℚ)
  let fR : ℝ[X] := (simplestCubic m).map (algebraMap ℤ ℝ)
  let fC : ℂ[X] := (simplestCubic m).map (algebraMap ℤ ℂ)
  let τ₁ : AdjoinRoot fQ →ₐ[ℚ] ℂ :=
    { toRingHom := Complex.ofRealHom.comp σ₁
      commutes' := fun q ↦ map_ratCast (Complex.ofRealHom.comp σ₁) q }
  let τ₂ : AdjoinRoot fQ →ₐ[ℚ] ℂ :=
    { toRingHom := Complex.ofRealHom.comp σ₂
      commutes' := fun q ↦ map_ratCast (Complex.ofRealHom.comp σ₂) q }
  let τ₃ : AdjoinRoot fQ →ₐ[ℚ] ℂ :=
    { toRingHom := Complex.ofRealHom.comp σ₃
      commutes' := fun q ↦ map_ratCast (Complex.ofRealHom.comp σ₃) q }
  have hfR_eq : fR = (X - C r₁) * (X - C r₂) * (X - C r₃) :=
    monic_cubic_eq_prod_three_roots ((simplestCubic_monic m).map _)
      (by simp only [(simplestCubic_monic m).natDegree_map, simplestCubic_natDegree])
      h12.ne (h12.trans h23).ne h23.ne hr₁ hr₂ hr₃
  have hfC_eq : fC = (X - C (r₁ : ℂ)) * (X - C (r₂ : ℂ)) * (X - C (r₃ : ℂ)) := by
    have hmap : fC = fR.map Complex.ofRealHom := by
      dsimp only [fC, fR]
      rw [Polynomial.map_map]
      congr 1
    rw [hmap, hfR_eq]
    simp
  have hτ_all : ∀ σ : AdjoinRoot fQ →ₐ[ℚ] ℂ, σ = τ₁ ∨ σ = τ₂ ∨ σ = τ₃ := by
    intro σ
    have hrootC : fC.eval (σ (AdjoinRoot.root fQ)) = 0 := by
      have hz := congrArg σ.toRingHom (AdjoinRoot.eval₂_root fQ)
      rw [map_zero, Polynomial.hom_eval₂] at hz
      have hcomm : σ.toRingHom.comp (AdjoinRoot.of fQ) = algebraMap ℚ ℂ := RingHom.ext_rat _ _
      rw [hcomm, ← eval_map] at hz
      have hmap : fQ.map (algebraMap ℚ ℂ) = fC := by
        dsimp only [fQ, fC]
        rw [Polynomial.map_map]
        congr 1
      rwa [hmap] at hz
    rw [hfC_eq, eval_mul, eval_mul, eval_sub, eval_sub, eval_sub, eval_X,
      eval_C, eval_C, eval_C, mul_eq_zero, mul_eq_zero, sub_eq_zero, sub_eq_zero,
      sub_eq_zero] at hrootC
    have hτ₁ : τ₁ (AdjoinRoot.root fQ) = (r₁ : ℂ) := by
      change ((σ₁ (AdjoinRoot.root fQ) : ℝ) : ℂ) = (r₁ : ℂ)
      rw [hσ₁]
    have hτ₂ : τ₂ (AdjoinRoot.root fQ) = (r₂ : ℂ) := by
      change ((σ₂ (AdjoinRoot.root fQ) : ℝ) : ℂ) = (r₂ : ℂ)
      rw [hσ₂]
    have hτ₃ : τ₃ (AdjoinRoot.root fQ) = (r₃ : ℂ) := by
      change ((σ₃ (AdjoinRoot.root fQ) : ℝ) : ℂ) = (r₃ : ℂ)
      rw [hσ₃]
    rcases hrootC with (h1 | h2) | h3
    · left
      exact AlgHom.toRingHom_injective
        (AdjoinRoot.ringHom_ext (RingHom.ext_rat _ _) (by change σ _ = τ₁ _; rw [h1, hτ₁]))
    · right; left
      exact AlgHom.toRingHom_injective
        (AdjoinRoot.ringHom_ext (RingHom.ext_rat _ _) (by change σ _ = τ₂ _; rw [h2, hτ₂]))
    · right; right
      exact AlgHom.toRingHom_injective
        (AdjoinRoot.ringHom_ext (RingHom.ext_rat _ _) (by change σ _ = τ₃ _; rw [h3, hτ₃]))
  have hτ12 : τ₁ ≠ τ₂ := fun h ↦ h12.ne (by
    have h' := congrArg (fun φ : AdjoinRoot fQ →ₐ[ℚ] ℂ ↦ φ (AdjoinRoot.root fQ)) h
    change ((σ₁ (AdjoinRoot.root fQ) : ℝ) : ℂ) = ((σ₂ (AdjoinRoot.root fQ) : ℝ) : ℂ) at h'
    rw [hσ₁, hσ₂] at h'
    exact Complex.ofReal_injective h')
  have hτ13 : τ₁ ≠ τ₃ := fun h ↦ (h12.trans h23).ne (by
    have h' := congrArg (fun φ : AdjoinRoot fQ →ₐ[ℚ] ℂ ↦ φ (AdjoinRoot.root fQ)) h
    change ((σ₁ (AdjoinRoot.root fQ) : ℝ) : ℂ) = ((σ₃ (AdjoinRoot.root fQ) : ℝ) : ℂ) at h'
    rw [hσ₁, hσ₃] at h'
    exact Complex.ofReal_injective h')
  have hτ23 : τ₂ ≠ τ₃ := fun h ↦ h23.ne (by
    have h' := congrArg (fun φ : AdjoinRoot fQ →ₐ[ℚ] ℂ ↦ φ (AdjoinRoot.root fQ)) h
    change ((σ₂ (AdjoinRoot.root fQ) : ℝ) : ℂ) = ((σ₃ (AdjoinRoot.root fQ) : ℝ) : ℂ) at h'
    rw [hσ₂, hσ₃] at h'
    exact Complex.ofReal_injective h')
  have huniv : (Finset.univ : Finset (AdjoinRoot fQ →ₐ[ℚ] ℂ)) = {τ₁, τ₂, τ₃} := by
    ext σ
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    exact hτ_all σ
  have hnormC : algebraMap ℚ ℂ (Algebra.norm ℚ x) = ∏ σ : AdjoinRoot fQ →ₐ[ℚ] ℂ, σ x :=
    Algebra.norm_eq_prod_embeddings ℚ ℂ x
  rw [huniv, Finset.prod_insert (by simp [hτ12, hτ13]),
    Finset.prod_insert (by simp [hτ23]), Finset.prod_singleton] at hnormC
  have hnormR : ((Algebra.norm ℚ x : ℚ) : ℂ) = ((σ₁ x * σ₂ x * σ₃ x : ℝ) : ℂ) := by
    rw [show ((Algebra.norm ℚ x : ℚ) : ℂ) = algebraMap ℚ ℂ (Algebra.norm ℚ x) from rfl, hnormC]
    change Complex.ofRealHom (σ₁ x) * (Complex.ofRealHom (σ₂ x) * Complex.ofRealHom (σ₃ x)) =
      ((σ₁ x * σ₂ x * σ₃ x : ℝ) : ℂ)
    simp only [Complex.ofRealHom_eq_coe]
    push_cast
    ring
  exact Complex.ofReal_injective hnormR

private lemma ne_neg_four_pow_four_adjoinRoot_simplestCubic (m : ℤ)
    (b : AdjoinRoot ((simplestCubic m).map (algebraMap ℤ ℚ))) :
    -4 * b ^ 4 ≠ AdjoinRoot.root ((simplestCubic m).map (algebraMap ℤ ℚ)) := by
  intro hb
  let fQ : ℚ[X] := (simplestCubic m).map (algebraMap ℤ ℚ)
  obtain ⟨_, _, r₃, _, _, _, hr₃_pos, _, _, _, _, hr₃_root⟩ :=
    exists_three_roots_simplestCubic_real m
  have hev3 : eval₂ (algebraMap ℚ ℝ) r₃ fQ = 0 := by
    dsimp only [fQ]
    rwa [eval₂_map, show (algebraMap ℚ ℝ).comp (algebraMap ℤ ℚ) = algebraMap ℤ ℝ from
      RingHom.ext_int _ _, ← eval_map]
  let σ₃ := AdjoinRoot.lift (algebraMap ℚ ℝ) r₃ hev3
  have hσ₃ : σ₃ (AdjoinRoot.root fQ) = r₃ := AdjoinRoot.lift_root _
  have h := congrArg σ₃ hb
  rw [map_mul, map_neg, map_ofNat, map_pow] at h
  change -4 * (σ₃ b) ^ 4 = σ₃ (AdjoinRoot.root fQ) at h
  rw [hσ₃] at h
  nlinarith [sq_nonneg ((σ₃ b) ^ 2)]

private lemma pow_prime_ne_adjoinRoot_simplestCubic (m : ℤ)
    [Fact (Irreducible ((simplestCubic m).map (algebraMap ℤ ℚ)))]
    {p : ℕ} (hp : p.Prime)
    (b : AdjoinRoot ((simplestCubic m).map (algebraMap ℤ ℚ))) :
    b ^ p ≠ AdjoinRoot.root ((simplestCubic m).map (algebraMap ℤ ℚ)) := by
  intro hb
  let fQ : ℚ[X] := (simplestCubic m).map (algebraMap ℤ ℚ)
  let α : AdjoinRoot fQ := AdjoinRoot.root fQ
  obtain ⟨r₁, r₂, r₃, hr₁_lt, hr₂_gt, hr₂_lt, hr₃_pos, hr₂_rel, hr₁_rel,
      hr₁_root, hr₂_root, hr₃_root⟩ :=
    exists_three_roots_simplestCubic_real m
  have h_eval2 : ∀ r : ℝ, ((simplestCubic m).map (algebraMap ℤ ℝ)).eval r = 0 →
      eval₂ (algebraMap ℚ ℝ) r fQ = 0 := fun r hr ↦ by
    dsimp only [fQ]
    rwa [eval₂_map, show (algebraMap ℚ ℝ).comp (algebraMap ℤ ℚ) = algebraMap ℤ ℝ from
      RingHom.ext_int _ _, ← eval_map]
  let σ₁ := AdjoinRoot.lift (algebraMap ℚ ℝ) r₁ (h_eval2 r₁ hr₁_root)
  let σ₂ := AdjoinRoot.lift (algebraMap ℚ ℝ) r₂ (h_eval2 r₂ hr₂_root)
  let σ₃ := AdjoinRoot.lift (algebraMap ℚ ℝ) r₃ (h_eval2 r₃ hr₃_root)
  have hσ₁ : σ₁ α = r₁ := AdjoinRoot.lift_root _
  have hσ₂ : σ₂ α = r₂ := AdjoinRoot.lift_root _
  have hσ₃ : σ₃ α = r₃ := AdjoinRoot.lift_root _
  rcases hp.eq_two_or_odd' with rfl | hodd
  · have h := congrArg σ₁ hb
    rw [map_pow, hσ₁] at h
    nlinarith [sq_nonneg (σ₁ b)]
  · have hp_ne2 : p ≠ 2 := by rintro rfl; exact absurd hodd (by decide)
    have hp3 : 3 ≤ p := by have := hp.two_le; omega
    have hα_poly : eval₂ (algebraMap ℤ (AdjoinRoot fQ)) α (simplestCubic m) = 0 := by
      have hz := AdjoinRoot.eval₂_root fQ
      dsimp only [fQ] at hz
      rwa [eval₂_map, show (AdjoinRoot.of fQ).comp (algebraMap ℤ ℚ) =
        algebraMap ℤ (AdjoinRoot fQ) from RingHom.ext_int _ _] at hz
    have hα_int : IsIntegral ℤ α := ⟨simplestCubic m, simplestCubic_monic m, hα_poly⟩
    have hb_int : IsIntegral ℤ b := IsIntegral.of_pow hp.pos (hb ▸ hα_int)
    let α₀ : 𝓞 (AdjoinRoot fQ) := ⟨α, hα_int⟩
    let b₀ : 𝓞 (AdjoinRoot fQ) := ⟨b, hb_int⟩
    have hα_unit : IsUnit (α₀ + 1) := by
      refine IsUnit.of_mul_eq_one (-(α₀ ^ 2 - (m + 1 : ℤ) • α₀ - 2)) ?_
      apply NumberField.RingOfIntegers.ext
      have hpoly : α ^ 3 - (m : AdjoinRoot fQ) * α ^ 2 - ((m : AdjoinRoot fQ) + 3) * α - 1 =
          0 := by
        simp only [simplestCubic_def, eval₂_sub, eval₂_pow, eval₂_X, eval₂_mul, eval₂_C,
          eval₂_one] at hα_poly
        rw [eq_intCast, eq_intCast, Int.cast_add, Int.cast_ofNat] at hα_poly
        exact hα_poly
      push_cast
      change (α + 1) * -(α ^ 2 - (m + 1 : ℤ) • α - 2) = 1
      rw [zsmul_eq_mul]
      push_cast
      linear_combination -hpoly
    have hbp_eq : b₀ ^ p - (-1 : 𝓞 (AdjoinRoot fQ)) ^ p = α₀ + 1 := by
      apply NumberField.RingOfIntegers.ext
      push_cast
      change b ^ p - (-1 : AdjoinRoot fQ) ^ p = α + 1
      rw [Odd.neg_one_pow hodd, sub_neg_eq_add, hb]
    have hb_unit : IsUnit (b₀ + 1) := by
      have hdvd : b₀ + 1 ∣ α₀ + 1 := by
        rw [← hbp_eq, show b₀ + 1 = b₀ - (-1) by ring]
        exact sub_dvd_pow_sub_pow b₀ (-1) p
      exact isUnit_of_dvd_unit hdvd hα_unit
    have hnorm_one : |Algebra.norm ℚ (b + 1)| = 1 := by
      have hn := NumberField.isUnit_iff_norm.mp hb_unit
      rw [NumberField.RingOfIntegers.coe_norm,
        show ((b₀ + 1 : 𝓞 (AdjoinRoot fQ)) : AdjoinRoot fQ) = b + 1 from rfl] at hn
      exact hn
    have hnorm_prod : ((Algebra.norm ℚ (b + 1) : ℚ) : ℝ) =
        σ₁ (b + 1) * σ₂ (b + 1) * σ₃ (b + 1) :=
      norm_adjoinRoot_simplestCubic_eq_prod_real m (by linarith) (by linarith)
        hr₁_root hr₂_root hr₃_root hσ₁ hσ₂ hσ₃ (b + 1)
    have hnorm_abs : |σ₁ (b + 1)| * |σ₂ (b + 1)| * |σ₃ (b + 1)| = 1 := by
      rw [← abs_mul, ← abs_mul, ← hnorm_prod, ← Rat.cast_abs, hnorm_one, Rat.cast_one]
    let b₁ : ℝ := σ₁ b
    let b₂ : ℝ := σ₂ b
    let b₃ : ℝ := σ₃ b
    have hb₁_pow : b₁ ^ p = r₁ := by
      have h := congrArg σ₁ hb; rw [map_pow] at h; exact h.trans hσ₁
    have hb₂_pow : b₂ ^ p = r₂ := by
      have h := congrArg σ₂ hb; rw [map_pow] at h; exact h.trans hσ₂
    have hb₃_pow : b₃ ^ p = r₃ := by
      have h := congrArg σ₃ hb; rw [map_pow] at h; exact h.trans hσ₃
    have hb₃_pos : 0 < b₃ := by
      by_contra! hle
      have hpow_le : b₃ ^ p ≤ 0 := hodd.pow_nonpos hle
      linarith
    have hb₂_lt0 : b₂ < 0 := by
      by_contra! hge
      have hpow_ge : 0 ≤ b₂ ^ p := pow_nonneg hge p
      linarith
    have hb₂_gt_neg1 : -1 < b₂ := by
      by_contra! hle
      have hpow_le : b₂ ^ p ≤ (-1 : ℝ) ^ p := hodd.strictMono_pow.monotone hle
      rw [Odd.neg_one_pow hodd] at hpow_le
      linarith
    have hb₁_lt_neg1 : b₁ < -1 := by
      by_contra! hge
      have hpow_ge : (-1 : ℝ) ^ p ≤ b₁ ^ p := hodd.strictMono_pow.monotone hge
      rw [Odd.neg_one_pow hodd] at hpow_ge
      linarith
    have hprod_pos : |b₁ + 1| * |b₂ + 1| * |b₃ + 1| = 1 := by
      simpa [b₁, b₂, b₃, map_add, map_one] using hnorm_abs
    have ha₁ : |b₁ + 1| = -b₁ - 1 := by
      rw [abs_of_neg (by linarith)]
      ring
    have ha₂ : |b₂ + 1| = 1 + b₂ := by
      rw [abs_of_pos (by linarith)]
      ring
    have ha₃ : |b₃ + 1| = b₃ + 1 := abs_of_pos (by linarith)
    have hr₂_val : r₂ = -1 / (b₃ ^ p + 1) := by rw [hr₂_rel, hb₃_pow]
    have hr₁_val : r₁ = -(b₃ ^ p + 1) / b₃ ^ p := by rw [hr₁_rel, hb₃_pow]
    have hub₁_pow : (1 + (-b₁ - 1)) ^ p = 1 + 1 / b₃ ^ p := by
      have hneg : 1 + (-b₁ - 1) = -b₁ := by ring
      rw [hneg, hodd.neg_pow, hb₁_pow, hr₁_val]
      have hbp_pos : 0 < b₃ ^ p := pow_pos hb₃_pos p
      field_simp
    have hbern₁ : 1 + (p : ℝ) * (-b₁ - 1) ≤ 1 + 1 / b₃ ^ p := by
      have hge : -2 ≤ -b₁ - 1 := by linarith
      exact (one_add_mul_le_pow hge p).trans hub₁_pow.le
    have hbound₁ : |b₁ + 1| ≤ 1 / (3 * b₃ ^ p) := by
      rw [ha₁]
      have hp_pos : (0 : ℝ) < p := by exact_mod_cast hp.pos
      have h3p : (3 : ℝ) ≤ p := by exact_mod_cast hp3
      have hbp_pos : 0 < b₃ ^ p := pow_pos hb₃_pos p
      have hmul : (p : ℝ) * (-b₁ - 1) ≤ 1 / b₃ ^ p := by linarith
      have hdiv : -b₁ - 1 ≤ 1 / ((p : ℝ) * b₃ ^ p) := by
        rw [le_div_iff₀ (mul_pos hp_pos hbp_pos)]
        calc (-b₁ - 1) * ((p : ℝ) * b₃ ^ p) = ((p : ℝ) * (-b₁ - 1)) * b₃ ^ p := by ring
          _ ≤ (1 / b₃ ^ p) * b₃ ^ p := mul_le_mul_of_nonneg_right hmul hbp_pos.le
          _ = 1 := div_mul_cancel₀ 1 hbp_pos.ne'
      refine hdiv.trans (one_div_le_one_div_of_le (mul_pos (by norm_num) hbp_pos) ?_)
      exact mul_le_mul_of_nonneg_right h3p hbp_pos.le
    have hlt_one : |b₁ + 1| * |b₂ + 1| * |b₃ + 1| < 1 := by
      rcases le_or_gt 1 b₃ with ht1 | ht1
      · have hbp3 : b₃ ^ 3 ≤ b₃ ^ p := pow_le_pow_right₀ ht1 hp3
        have hbound₁' : |b₁ + 1| ≤ 1 / (3 * b₃ ^ 3) :=
          hbound₁.trans (one_div_le_one_div_of_le (mul_pos (by norm_num) (pow_pos hb₃_pos 3))
            (mul_le_mul_of_nonneg_left hbp3 (by norm_num)))
        have hbound₂ : |b₂ + 1| ≤ 1 := by rw [ha₂]; linarith
        have hmul12 : |b₁ + 1| * |b₂ + 1| ≤ 1 / (3 * b₃ ^ 3) := by
          calc |b₁ + 1| * |b₂ + 1| ≤ (1 / (3 * b₃ ^ 3)) * 1 :=
                mul_le_mul hbound₁' hbound₂ (abs_nonneg _) (by positivity)
            _ = 1 / (3 * b₃ ^ 3) := mul_one _
        have hmul123 : |b₁ + 1| * |b₂ + 1| * |b₃ + 1| ≤ (b₃ + 1) / (3 * b₃ ^ 3) := by
          rw [ha₃]
          calc |b₁ + 1| * |b₂ + 1| * (b₃ + 1) ≤ (1 / (3 * b₃ ^ 3)) * (b₃ + 1) :=
                mul_le_mul_of_nonneg_right hmul12 (by linarith)
            _ = (b₃ + 1) / (3 * b₃ ^ 3) := by ring
        have hlt_rat : (b₃ + 1) / (3 * b₃ ^ 3) < 1 := by
          rw [div_lt_one (mul_pos (by norm_num) (pow_pos hb₃_pos 3))]
          nlinarith [sq_nonneg (b₃ - 1)]
        exact hmul123.trans_lt hlt_rat
      · set u₂ : ℝ := 1 / (-b₂) - 1
        have hnb₂_pos : 0 < -b₂ := by linarith
        have hu₂_pos : 0 < u₂ := by
          dsimp only [u₂]
          have : 1 < 1 / (-b₂) := one_lt_one_div hnb₂_pos (by linarith)
          linarith
        have hub₂_pow : (1 + u₂) ^ p = b₃ ^ p + 1 := by
          have h1u : 1 + u₂ = 1 / (-b₂) := by dsimp only [u₂]; ring
          rw [h1u, one_div, inv_pow, hodd.neg_pow, hb₂_pow, hr₂_val]
          have hden : b₃ ^ p + 1 ≠ 0 := by positivity
          field_simp
        have hbern₂ : 1 + (p : ℝ) * u₂ ≤ b₃ ^ p + 1 :=
          (one_add_mul_le_pow (by linarith : -2 ≤ u₂) p).trans hub₂_pow.le
        have hu₂_le : u₂ ≤ b₃ ^ p / 3 := by
          have h3p : (3 : ℝ) ≤ p := by exact_mod_cast hp3
          have hmul : (p : ℝ) * u₂ ≤ b₃ ^ p := by linarith
          have h3mul : 3 * u₂ ≤ (p : ℝ) * u₂ := mul_le_mul_of_nonneg_right h3p hu₂_pos.le
          linarith
        have hbound₂ : |b₂ + 1| ≤ b₃ ^ p / 3 := by
          have h1u : 1 + u₂ = 1 / (-b₂) := by dsimp only [u₂]; ring
          have ha₂_eq : |b₂ + 1| = u₂ / (1 + u₂) := by
            rw [ha₂, eq_div_iff (by linarith : (1 + u₂) ≠ 0)]
            have hnb₂ : (-b₂) * (1 + u₂) = 1 := by
              rw [h1u, one_div, mul_inv_cancel₀ (by linarith)]
            calc (1 + b₂) * (1 + u₂) = (1 + u₂) - (-b₂) * (1 + u₂) := by ring
              _ = (1 + u₂) - 1 := by rw [hnb₂]
              _ = u₂ := by ring
          rw [ha₂_eq]
          have hle_u₂ : u₂ / (1 + u₂) ≤ u₂ := div_le_self hu₂_pos.le (by linarith)
          exact hle_u₂.trans hu₂_le
        have hbp_pos : 0 < b₃ ^ p := pow_pos hb₃_pos p
        have hmul12 : |b₁ + 1| * |b₂ + 1| ≤ 1 / 9 := by
          calc |b₁ + 1| * |b₂ + 1| ≤ (1 / (3 * b₃ ^ p)) * (b₃ ^ p / 3) :=
                mul_le_mul hbound₁ hbound₂ (abs_nonneg _) (by positivity)
            _ = 1 / 9 := by field_simp; norm_num
        have ha₃_lt : |b₃ + 1| < 2 := by rw [ha₃]; linarith
        calc |b₁ + 1| * |b₂ + 1| * |b₃ + 1| ≤ (1 / 9) * 2 :=
              mul_le_mul hmul12 ha₃_lt.le (abs_nonneg _) (by positivity)
          _ < 1 := by norm_num
    linarith

/-- For every `m : ℤ` and `0 < k`, `(simplestCubic m).comp (X ^ k)` is irreducible over `ℚ`. -/
theorem irreducible_simplestCubic_comp_X_pow (m : ℤ) {k : ℕ} (hk : 0 < k) :
    Irreducible (((simplestCubic m).comp (X ^ k)).map (algebraMap ℤ ℚ)) := by
  have hirr := irreducible_simplestCubic_map_rat m
  have : Fact (Irreducible ((simplestCubic m).map (algebraMap ℤ ℚ))) := ⟨hirr⟩
  rw [Polynomial.map_comp, Polynomial.map_pow, Polynomial.map_X, Polynomial.irreducible_comp_iff]
  refine ⟨hirr, ?_⟩
  rw [Polynomial.map_pow, Polynomial.map_X]
  exact TauCeti.X_pow_sub_C_irreducible_of_forall_prime hk.ne'
    (fun p hp _ b ↦ pow_prime_ne_adjoinRoot_simplestCubic m hp b)
    (fun _ b ↦ ne_neg_four_pow_four_adjoinRoot_simplestCubic m b)

end Irreducibility

/-! ### 3. Modular splitting and Proposition `\label{hi}` -/

section SimplestCubicProposition

/-- Whenever `simplestCubic m` is reducible modulo a prime `p`, it splits completely over
`ZMod p`. -/
theorem splits_simplestCubic_map_zmod_of_not_irreducible {p : ℕ} (hp : p.Prime) (m : ℤ)
    (hnot : ¬ Irreducible ((simplestCubic m).map (Int.castRingHom (ZMod p)))) :
    ((simplestCubic m).map (Int.castRingHom (ZMod p))).Splits := by
  have : Fact p.Prime := ⟨hp⟩
  let π := Int.castRingHom (ZMod p)
  set f_bar : (ZMod p)[X] := (simplestCubic m).map π
  have hmon : f_bar.Monic := (simplestCubic_monic m).map π
  have hdeg : f_bar.natDegree = 3 := by
    rw [show f_bar = (simplestCubic m).map π from rfl,
      (simplestCubic_monic m).natDegree_map, simplestCubic_natDegree]
  have hex : ∃ r : ZMod p, f_bar.IsRoot r := by
    by_contra! hno
    exact hnot (Polynomial.irreducible_of_degree_le_three_of_not_isRoot (by rw [hdeg]; decide)
      fun x hx ↦ hno x hx)
  obtain ⟨r, hr⟩ := hex
  have hr0 : r ≠ 0 := by
    rintro rfl
    have hev0 : f_bar.eval 0 = -1 := by simp [f_bar, simplestCubic_def]
    rw [IsRoot.def, hev0] at hr
    exact neg_ne_zero.mpr one_ne_zero hr
  have hr_neg1 : r ≠ -1 := by
    rintro rfl
    have hev1 : f_bar.eval (-1) = 1 := by simp [f_bar, simplestCubic_def]; ring
    rw [IsRoot.def, hev1] at hr
    exact one_ne_zero hr
  have hr1_ne : r + 1 ≠ 0 := fun h ↦ hr_neg1 (eq_neg_of_add_eq_zero_left h)
  have hf_eval : ∀ x : ZMod p,
      f_bar.eval x = x ^ 3 - (m : ZMod p) * x ^ 2 - ((m : ZMod p) + 3) * x - 1 := by
    intro x
    simp [f_bar, simplestCubic_def, π]
  have hreq : r ^ 3 - (m : ZMod p) * r ^ 2 - ((m : ZMod p) + 3) * r - 1 = 0 := by
    rwa [← hf_eval, ← IsRoot.def]
  by_cases hcyc : r ^ 2 + r + 1 = 0
  · have hm_eq : (m : ZMod p) = 3 * r := by
      linear_combination hreq - (r - 1 - (m : ZMod p)) * hcyc
    have hr3 : r ^ 3 = 1 := by linear_combination (r - 1) * hcyc
    have hfac : f_bar = (X - C r) ^ 3 := by
      simp only [f_bar, simplestCubic_def, Polynomial.map_sub, Polynomial.map_pow,
        Polynomial.map_mul, Polynomial.map_X, Polynomial.map_C, Polynomial.map_one]
      change X ^ 3 - C (m : ZMod p) * X ^ 2 - C ((m + 3 : ℤ) : ZMod p) * X - 1 =
        (X - C r) ^ 3
      rw [Int.cast_add, Int.cast_ofNat, hm_eq,
        show (3 * r + 3 : ZMod p) = -(3 * r ^ 2) by linear_combination 3 * hcyc,
        show (1 : (ZMod p)[X]) = C (r ^ 3) by rw [hr3, C_1]]
      simp only [C_neg, C_mul, C_ofNat, C_pow]
      ring
    rw [hfac]
    exact (Splits.X_sub_C r).pow 3
  · let r₂ : ZMod p := -1 / (r + 1)
    let r₃ : ZMod p := -(r + 1) / r
    have hr₁_root : f_bar.eval r = 0 := hr
    have hr₂_root : f_bar.eval r₂ = 0 := by
      rw [hf_eval]
      dsimp only [r₂]
      field_simp
      linear_combination -hreq
    have hr₃_root : f_bar.eval r₃ = 0 := by
      rw [hf_eval]
      dsimp only [r₃]
      field_simp
      linear_combination hreq
    have h12 : r ≠ r₂ := fun h ↦ hcyc (by
      dsimp only [r₂] at h
      rw [eq_div_iff hr1_ne] at h
      linear_combination h)
    have h13 : r ≠ r₃ := fun h ↦ hcyc (by
      dsimp only [r₃] at h
      rw [eq_div_iff hr0] at h
      linear_combination h)
    have h23 : r₂ ≠ r₃ := fun h ↦ hcyc (by
      dsimp only [r₂, r₃] at h
      rw [div_eq_div_iff hr1_ne hr0] at h
      linear_combination h)
    rw [monic_cubic_eq_prod_three_roots hmon hdeg h12 h13 h23 hr₁_root hr₂_root hr₃_root]
    exact ((Splits.X_sub_C r).mul (Splits.X_sub_C r₂)).mul (Splits.X_sub_C r₃)

private lemma not_dvd_intIndex_simplestCubic_comp_X_sq (m : ℤ) :
    ¬ 2 ∣ intIndex (f := (simplestCubic m).comp (X ^ 2))
      (monic_comp_X_pow (simplestCubic_monic m) (by decide))
      (irreducible_simplestCubic_comp_X_pow m (by decide)) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let π := Int.castRingHom (ZMod 2)
  set f : ℤ[X] := simplestCubic m
  have hirr2 : Irreducible (f.map π) := irreducible_simplestCubic_mod_two m
  rw [not_dvd_intIndex_comp_X_pow_prime_iff_isCoprime Nat.prime_two (simplestCubic_monic m)]
  refine (hirr2.coprime_iff_not_dvd.mpr ?_).symm
  have hnot_dvd_of_rem : ∀ Q R : (ZMod 2)[X],
      (intDiv 2 (f.comp (X ^ 2) - f ^ 2)).map π = f.map π * Q + R →
      R ≠ 0 → R.natDegree ≤ 2 → ¬ f.map π ∣ (intDiv 2 (f.comp (X ^ 2) - f ^ 2)).map π := by
    intro Q R hdecomp hR_ne hR_deg hdvd
    rw [hdecomp] at hdvd
    have hdvd_R : f.map π ∣ R := (dvd_add_right (dvd_mul_right _ Q)).mp hdvd
    have hle := Polynomial.natDegree_le_of_dvd hdvd_R hR_ne
    rw [(simplestCubic_monic m).natDegree_map, simplestCubic_natDegree] at hle
    omega
  have h2z : (2 : (ZMod 2)[X]) = 0 := by
    rw [← C_ofNat, show (2 : ZMod 2) = 0 from rfl, C_0]
  have hz2_even : ∀ k : ℤ, π (2 * k) = 0 := fun k ↦ by
    rw [map_mul, show π 2 = 0 from rfl, zero_mul]
  have hz2_odd : ∀ k : ℤ, π (2 * k + 1) = 1 := fun k ↦ by
    rw [map_add, hz2_even k, zero_add, map_one]
  have hC_even_add : ∀ a b : ℤ, C (π (2 * a + b)) = C (π b) := fun a b ↦ by
    rw [map_add, hz2_even a, zero_add]
  have hneg1 : (-1 : (ZMod 2)[X]) = 1 := by
    rw [← C_1, ← C_neg]
    congr 1
  rcases Int.even_or_odd' m with ⟨q, rfl | rfl⟩
  · set c₀ : ℤ[X] := C (2 * q) * X ^ 5 + C (-2 * q ^ 2 + q + 3) * X ^ 4 +
      C (-4 * q ^ 2 - 6 * q + 1) * X ^ 3 + C (-2 * q ^ 2 - 9 * q - 6) * X ^ 2 +
      C (-2 * q - 3) * X - 1
    have hc_eq : intDiv 2 (f.comp (X ^ 2) - f ^ 2) = c₀ := by
      refine intDiv_eq_of_C_mul_eq (by decide) ?_
      simp [f, c₀, simplestCubic_def]
      ring
    set q₀ : ZMod 2 := π q
    let Q : (ZMod 2)[X] := C (q₀ + 1) * X + 1
    let R : (ZMod 2)[X] := X ^ 2 + C (q₀ + 1) * X
    refine hnot_dvd_of_rem Q R ?_ (fun h0 ↦ by
        have hc := congrArg (fun p : (ZMod 2)[X] ↦ p.coeff 2) h0
        simp [R, coeff_one] at hc) (by dsimp only [R]; compute_degree!)
    have hf_map : f.map π = X ^ 3 + X + 1 := by
      simp only [f, simplestCubic_def, Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_mul,
        Polynomial.map_X, Polynomial.map_C, Polynomial.map_one]
      rw [hz2_even q, C_0, zero_mul, sub_zero, show (2 * q + 3 : ℤ) = 2 * (q + 1) + 1 by ring,
        hz2_odd (q + 1), C_1, one_mul, sub_eq_add_neg, sub_eq_add_neg, hneg1,
        show -(X : (ZMod 2)[X]) = X by rw [← neg_one_mul, hneg1, one_mul]]
    have hc_map : c₀.map π = C (q₀ + 1) * X ^ 4 + X ^ 3 + C q₀ * X ^ 2 + X + 1 := by
      simp only [c₀, Polynomial.map_sub, Polynomial.map_add, Polynomial.map_mul,
        Polynomial.map_pow, Polynomial.map_X, Polynomial.map_C, Polynomial.map_one]
      rw [hz2_even q, C_0, zero_mul, zero_add,
        show (-2 * q ^ 2 + q + 3 : ℤ) = 2 * (-q ^ 2 + 1) + (q + 1) by ring, hC_even_add,
        map_add, map_one,
        show (-4 * q ^ 2 - 6 * q + 1 : ℤ) = 2 * (-2 * q ^ 2 - 3 * q) + 1 by ring,
        hz2_odd, C_1, one_mul,
        show (-2 * q ^ 2 - 9 * q - 6 : ℤ) = 2 * (-q ^ 2 - 5 * q - 3) + q by ring, hC_even_add,
        show (-2 * q - 3 : ℤ) = 2 * (-q - 2) + 1 by ring, hz2_odd, C_1, one_mul,
        sub_eq_add_neg, hneg1]
    rw [hc_eq, hc_map, hf_map, ← sub_eq_zero]
    calc (C (q₀ + 1) * X ^ 4 + X ^ 3 + C q₀ * X ^ 2 + X + 1) -
          ((X ^ 3 + X + 1) * Q + R)
        = -(2 * (X ^ 2 + C (q₀ + 1) * X)) := by
          dsimp only [Q, R]
          simp only [C_add, C_1]
          ring
      _ = 0 := by rw [h2z, zero_mul, neg_zero]
  · set c₀ : ℤ[X] := C (2 * q + 1) * X ^ 5 + C (-2 * q ^ 2 - q + 3) * X ^ 4 +
      C (-4 * q ^ 2 - 10 * q - 3) * X ^ 3 + C (-2 * q ^ 2 - 11 * q - 11) * X ^ 2 +
      C (-2 * q - 4) * X - 1
    have hc_eq : intDiv 2 (f.comp (X ^ 2) - f ^ 2) = c₀ := by
      refine intDiv_eq_of_C_mul_eq (by decide) ?_
      simp [f, c₀, simplestCubic_def]
      ring
    set q₀ : ZMod 2 := π q
    let Q : (ZMod 2)[X] := X ^ 2 + C q₀ * X + C (q₀ + 1)
    let R : (ZMod 2)[X] := X ^ 2 + C q₀ * (X + 1)
    refine hnot_dvd_of_rem Q R ?_ (fun h0 ↦ by
        have hc := congrArg (fun p : (ZMod 2)[X] ↦ p.coeff 2) h0
        simp [R, coeff_one, coeff_X] at hc) (by dsimp only [R]; compute_degree!)
    have hf_map : f.map π = X ^ 3 + X ^ 2 + 1 := by
      simp only [f, simplestCubic_def, Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_mul,
        Polynomial.map_X, Polynomial.map_C, Polynomial.map_one]
      rw [hz2_odd q, C_1, one_mul,
        show (2 * q + 1 + 3 : ℤ) = 2 * (q + 2) by ring, hz2_even (q + 2), C_0, zero_mul,
        sub_zero, sub_eq_add_neg, sub_eq_add_neg, hneg1,
        show -(X ^ 2 : (ZMod 2)[X]) = X ^ 2 by rw [← neg_one_mul, hneg1, one_mul]]
    have hc_map : c₀.map π =
        X ^ 5 + C (q₀ + 1) * X ^ 4 + X ^ 3 + C (q₀ + 1) * X ^ 2 + 1 := by
      simp only [c₀, Polynomial.map_sub, Polynomial.map_add, Polynomial.map_mul,
        Polynomial.map_pow, Polynomial.map_X, Polynomial.map_C, Polynomial.map_one]
      rw [hz2_odd q, C_1, one_mul,
        show (-2 * q ^ 2 - q + 3 : ℤ) = 2 * (-q ^ 2 - q + 1) + (q + 1) by ring, hC_even_add,
        show (-4 * q ^ 2 - 10 * q - 3 : ℤ) = 2 * (-2 * q ^ 2 - 5 * q - 2) + 1 by ring,
        hz2_odd, C_1, one_mul,
        show (-2 * q ^ 2 - 11 * q - 11 : ℤ) = 2 * (-q ^ 2 - 6 * q - 6) + (q + 1) by ring,
        hC_even_add,
        show (-2 * q - 4 : ℤ) = 2 * (-q - 2) by ring, hz2_even, C_0, zero_mul, add_zero,
        sub_eq_add_neg, hneg1]
      simp only [map_add, map_one]
      rfl
    rw [hc_eq, hc_map, hf_map, ← sub_eq_zero]
    calc (X ^ 5 + C (q₀ + 1) * X ^ 4 + X ^ 3 + C (q₀ + 1) * X ^ 2 + 1) -
          ((X ^ 3 + X ^ 2 + 1) * Q + R)
        = -(2 * (C q₀ * X ^ 3 + X ^ 2 + C q₀ * X + C q₀)) := by
          dsimp only [Q, R]
          simp only [C_add, C_1]
          ring
      _ = 0 := by rw [h2z, zero_mul, neg_zero]

private lemma simplestCubic_eval_pow_prime_mod_sq_iff {p : ℕ} (hp : p.Prime)
    (m : ℤ) {r : ℕ} (hr1 : 1 ≤ r) (hr2 : r ≤ p - 2) :
    ¬ (p : ℤ) ^ 2 ∣ (simplestCubic m).eval ((r : ℤ) ^ p) ↔
      (m : ZMod (p ^ 2)) ≠
        ((r : ZMod (p ^ 2)) ^ (3 * p) - 3 * (r : ZMod (p ^ 2)) ^ p - 1) *
          ((r : ZMod (p ^ 2)) ^ p * ((r : ZMod (p ^ 2)) ^ p + 1))⁻¹ := by
  have : Fact p.Prime := ⟨hp⟩
  have hrp : r < p := by have := hp.two_le; omega
  have hr1p : r + 1 < p := by omega
  let z : ZMod (p ^ 2) := (r : ZMod (p ^ 2)) ^ p
  let d : ZMod (p ^ 2) := z * (z + 1)
  have hcop_r : Nat.Coprime r p :=
    (hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hr1 hrp)).symm
  have hz_unit : IsUnit z :=
    ((ZMod.isUnit_iff_coprime r (p ^ 2)).mpr (hcop_r.pow_right 2)).pow p
  have hnot_dvd_rp1 : ¬ p ∣ r ^ p + 1 := by
    intro hdvd
    have h0 : ((r ^ p + 1 : ℕ) : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hdvd
    rw [Nat.cast_add, Nat.cast_pow, Nat.cast_one, ZMod.pow_card, ← Nat.cast_one,
      ← Nat.cast_add, ZMod.natCast_eq_zero_iff] at h0
    exact Nat.not_dvd_of_pos_of_lt (Nat.succ_pos r) hr1p h0
  have hz1_unit : IsUnit (z + 1) := by
    have hcop := (hp.coprime_iff_not_dvd.mpr hnot_dvd_rp1).symm.pow_right 2
    have hu := (ZMod.isUnit_iff_coprime (r ^ p + 1) (p ^ 2)).mpr hcop
    simpa [z, Nat.cast_add, Nat.cast_pow, Nat.cast_one] using hu
  have hd_unit : IsUnit d := hz_unit.mul hz1_unit
  have hd_inv : d * d⁻¹ = 1 := ZMod.mul_inv_of_unit d hd_unit
  have hdiv_iff : ∀ a b : ZMod (p ^ 2), a - b * d = 0 ↔ b = a * d⁻¹ := by
    intro a b
    rw [sub_eq_zero, eq_comm]
    constructor
    · intro h
      calc b = b * 1 := (mul_one b).symm
        _ = b * (d * d⁻¹) := by rw [hd_inv]
        _ = (b * d) * d⁻¹ := (mul_assoc _ _ _).symm
        _ = a * d⁻¹ := by rw [h]
    · intro h
      rw [h, mul_assoc, mul_comm d⁻¹ d, hd_inv, mul_one]
  refine not_congr ?_
  rw [show (p : ℤ) ^ 2 = ((p ^ 2 : ℕ) : ℤ) by push_cast; rfl, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
  have heval_cast :
      (((simplestCubic m).eval ((r : ℤ) ^ p) : ℤ) : ZMod (p ^ 2)) =
        ((r : ZMod (p ^ 2)) ^ (3 * p) - 3 * (r : ZMod (p ^ 2)) ^ p - 1) -
          (m : ZMod (p ^ 2)) * d := by
    simp only [simplestCubic_def, eval_sub, eval_pow, eval_X, eval_mul, eval_C, eval_one]
    push_cast
    change z ^ 3 - (m : ZMod (p ^ 2)) * z ^ 2 - ((m : ZMod (p ^ 2)) + 3) * z - 1 =
      (r : ZMod (p ^ 2)) ^ (3 * p) - 3 * z - 1 - (m : ZMod (p ^ 2)) * (z * (z + 1))
    rw [show (r : ZMod (p ^ 2)) ^ (3 * p) = z ^ 3 by dsimp only [z]; rw [← pow_mul, mul_comm 3 p]]
    ring
  rw [heval_cast, hdiv_iff]

/-- **Proposition `\label{hi}`.** Let `m : ℤ`, `0 < k`, and suppose `simplestCubic m` is reducible
modulo every odd prime `p ∣ k`. Then `(simplestCubic m).comp (X ^ k)` is monogenic if and only if
`simplestCubic m` is monogenic and
`m ≢ (r ^ (3 * p) - 3 * r ^ p - 1) * (r ^ p * (r ^ p + 1))⁻¹ (mod p ^ 2)` for every odd prime
`p ∣ k` and every `1 ≤ r ≤ p - 2`. -/
theorem isMonogenic_simplestCubic_comp_X_pow_iff (m : ℤ) {k : ℕ} (hk : 0 < k)
    (hred : ∀ p : ℕ, p.Prime → Odd p → p ∣ k →
      ¬ Irreducible ((simplestCubic m).map (Int.castRingHom (ZMod p)))) :
    IsMonogenic ((simplestCubic m).comp (X ^ k)) ↔
      IsMonogenic (simplestCubic m) ∧
        ∀ p : ℕ, p.Prime → Odd p → p ∣ k → ∀ r : ℕ, 1 ≤ r → r ≤ p - 2 →
          (m : ZMod (p ^ 2)) ≠
            ((r : ZMod (p ^ 2)) ^ (3 * p) - 3 * (r : ZMod (p ^ 2)) ^ p - 1) *
              ((r : ZMod (p ^ 2)) ^ p * ((r : ZMod (p ^ 2)) ^ p + 1))⁻¹ := by
  rcases eq_or_lt_of_le (Nat.succ_le_of_lt hk) with h1 | hk_gt1
  · rw [← h1]
    simp only [pow_one, comp_X]
    exact ⟨fun h ↦ ⟨h, fun p hp _ hp1 ↦ absurd hp1 hp.not_dvd_one⟩, fun h ↦ h.1⟩
  · have hirr := irreducible_simplestCubic_comp_X_pow m hk
    have hsqf : Squarefree ((simplestCubic m).eval 0) := by
      rw [simplestCubic_eval_zero]
      exact (Int.isUnit_iff.mpr (Or.inr rfl)).squarefree
    rw [isMonogenic_comp_X_pow_iff (simplestCubic_monic m) hk_gt1 hirr]
    have hp_cond : ∀ (p : ℕ) (hp : p.Prime) (hpk : p ∣ k),
        ¬ p ∣ intIndex
            (monic_comp_X_pow (simplestCubic_monic m) hp.pos)
            (irreducible_map_rat_comp_X_pow_of_dvd hpk hirr) ↔
          (Odd p → ∀ r : ℕ, 1 ≤ r → r ≤ p - 2 →
            (m : ZMod (p ^ 2)) ≠
              ((r : ZMod (p ^ 2)) ^ (3 * p) - 3 * (r : ZMod (p ^ 2)) ^ p - 1) *
                ((r : ZMod (p ^ 2)) ^ p * ((r : ZMod (p ^ 2)) ^ p + 1))⁻¹) := by
      intro p hp hpk
      rcases hp.eq_two_or_odd' with rfl | hodd
      · refine iff_of_true ?_ (fun h ↦ absurd h (by decide))
        convert not_dvd_intIndex_simplestCubic_comp_X_sq m
      · have hsplit := splits_simplestCubic_map_zmod_of_not_irreducible hp m (hred p hp hodd hpk)
        rw [not_dvd_intIndex_comp_X_pow_prime_iff_of_splits hp (simplestCubic_monic m) hsplit]
        refine ⟨fun h _ r hr1 hr2 ↦
          (simplestCubic_eval_pow_prime_mod_sq_iff hp m hr1 hr2).mp
            (h r (by have := hp.two_le; omega)), fun h r hrp ↦ ?_⟩
        rcases eq_or_ne r 0 with rfl | hr0
        · rw [Nat.cast_zero, zero_pow hp.ne_zero, simplestCubic_eval_zero]
          intro h1
          have h1nat : p ^ 2 ∣ 1 := Int.natCast_dvd.mp (dvd_neg.mp h1)
          have h2le : 2 ≤ p := hp.two_le
          have hp2_1 := Nat.dvd_one.mp h1nat
          nlinarith
        · rcases eq_or_ne r (p - 1) with rfl | hr_top
          · have hp1_pow : (((p - 1 : ℕ) : ZMod (p ^ 2))) ^ p = -1 := by
              have hcast : ((p - 1 : ℕ) : ZMod (p ^ 2)) = (p : ZMod (p ^ 2)) + (-1) := by
                rw [Nat.cast_sub hp.pos, Nat.cast_one, sub_eq_add_neg]
              rw [hcast, add_pow, Finset.sum_range_succ']
              have hzero : ∑ x ∈ Finset.range p,
                  (p : ZMod (p ^ 2)) ^ (x + 1) * (-1) ^ (p - (x + 1)) *
                    (p.choose (x + 1) : ZMod (p ^ 2)) = 0 := by
                refine Finset.sum_eq_zero fun x _ ↦ ?_
                rcases eq_or_ne x 0 with rfl | hx0
                · rw [zero_add, pow_one, Nat.choose_one_right,
                    show (p : ZMod (p ^ 2)) * (-1) ^ (p - 1) * (p : ZMod (p ^ 2)) =
                      ((p ^ 2 : ℕ) : ZMod (p ^ 2)) * (-1) ^ (p - 1) by
                      push_cast; ring,
                    ZMod.natCast_self, zero_mul]
                · have hx2 : x + 1 = 2 + (x - 1) := by omega
                  rw [hx2, pow_add,
                    show (p : ZMod (p ^ 2)) ^ 2 = ((p ^ 2 : ℕ) : ZMod (p ^ 2)) by push_cast; rfl,
                    ZMod.natCast_self, zero_mul, zero_mul, zero_mul]
              rw [hzero, zero_add, pow_zero, one_mul, Nat.sub_zero, Nat.choose_zero_right,
                Nat.cast_one, mul_one, Odd.neg_one_pow hodd]
            intro hdiv
            have hz : (((simplestCubic m).eval (((p - 1 : ℕ) : ℤ) ^ p) : ℤ) : ZMod (p ^ 2)) = 0 :=
              (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr
                (by simpa [show ((p ^ 2 : ℕ) : ℤ) = (p : ℤ) ^ 2 by push_cast; rfl] using hdiv)
            have hmap : (((simplestCubic m).eval (((p - 1 : ℕ) : ℤ) ^ p) : ℤ) : ZMod (p ^ 2)) =
                1 := by
              simp only [simplestCubic_def, eval_sub, eval_pow, eval_X, eval_mul, eval_C,
                eval_one]
              push_cast
              rw [hp1_pow]
              ring
            rw [hmap] at hz
            have : NeZero (p ^ 2) := ⟨pow_ne_zero 2 hp.ne_zero⟩
            have hp2_ne1 : p ^ 2 ≠ 1 := by
              have h2le : 2 ≤ p := hp.two_le
              nlinarith
            have h01 : (1 : ZMod (p ^ 2)) ≠ 0 := by
              intro h
              have hv := congrArg ZMod.val h
              rw [ZMod.val_one'' hp2_ne1, ZMod.val_zero] at hv
              exact one_ne_zero hv
            exact h01 hz
          · exact (simplestCubic_eval_pow_prime_mod_sq_iff hp m
              (by omega) (by omega)).mpr (h hodd r (by omega) (by omega))
    constructor
    · rintro ⟨hmono, hpidx, -⟩
      exact ⟨hmono, fun p hp hodd hpk ↦ (hp_cond p hp hpk).mp (hpidx p hp hpk) hodd⟩
    · rintro ⟨hmono, hcond⟩
      refine ⟨hmono, fun p hp hpk ↦ (hp_cond p hp hpk).mpr (fun hodd ↦ hcond p hp hodd hpk), hsqf⟩

end SimplestCubicProposition

/-! ### 4. Non-vacuity witness and `k = 13, m = 71` counterexample remark -/

section WitnessesAndRemark

private lemma not_dvd_intIndex_of_map_eq_X_sub_C_cube {p : ℕ} (hp : p.Prime) {f : ℤ[X]}
    (hf : f.Monic) (hirr : Irreducible (f.map (algebraMap ℤ ℚ))) (a : ℤ)
    (hmap : f.map (Int.castRingHom (ZMod p)) = (X - C (a : ZMod p)) ^ 3)
    (ha : ¬ (p : ℤ) ^ 2 ∣ f.eval a) : ¬ p ∣ intIndex hf hirr := by
  have : Fact p.Prime := ⟨hp⟩
  let π := Int.castRingHom (ZMod p)
  rw [dvd_intIndex_iff_exists_mem_span_sq hf hirr hp]
  rintro ⟨g, hg_mon, hg_irr, hmem⟩
  have hmem_sq := (Ideal.mem_span_int_prime_monic_sq_iff hg_mon).mp hmem
  have hdvd_cube : (g.map π) ^ 2 ∣ (X - C (a : ZMod p)) ^ 3 := by
    rw [← hmap]
    exact hmem_sq.2
  have hdvd_lin : g.map π ∣ X - C (a : ZMod p) :=
    hg_irr.prime.dvd_of_dvd_pow (dvd_trans (dvd_pow_self _ two_ne_zero) hdvd_cube)
  have hlin_irr : Irreducible (X - C (a : ZMod p)) := irreducible_X_sub_C _
  have hg_eq : g.map π = (X - C a).map π := by
    rw [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C, Int.coe_castRingHom]
    exact Polynomial.eq_of_monic_of_associated (hg_mon.map π) (monic_X_sub_C _)
      (hg_irr.associated_of_dvd hlin_irr hdvd_lin)
  have hspan_eq : Ideal.span {(p : ℤ[X]), g} = Ideal.span {(p : ℤ[X]), X - C a} := by
    apply le_antisymm
    · rw [Ideal.span_le, Set.pair_subset_iff]
      refine ⟨Ideal.subset_span (Set.mem_insert _ _), ?_⟩
      rw [SetLike.mem_coe, Ideal.mem_span_int_prime_monic_iff_dvd (monic_X_sub_C a), ← hg_eq]
    · rw [Ideal.span_le, Set.pair_subset_iff]
      refine ⟨Ideal.subset_span (Set.mem_insert _ _), ?_⟩
      rw [SetLike.mem_coe, Ideal.mem_span_int_prime_monic_iff_dvd hg_mon, hg_eq]
  rw [hspan_eq, Ideal.mem_span_int_prime_monic_sq_iff (monic_X_sub_C a),
    modByMonic_X_sub_C_eq_C_eval] at hmem
  obtain ⟨q, hq⟩ := hmem.1
  rw [← C_eq_natCast, ← C_pow] at hq
  have h0 := congrArg (fun r : ℤ[X] ↦ r.coeff 0) hq
  rw [coeff_C_zero, coeff_C_mul] at h0
  exact ha ⟨q.coeff 0, h0⟩

/-- Non-vacuity witness for Proposition `\label{hi}`: `((simplestCubic 0).comp (X ^ 3))` is
monogenic. -/
theorem isMonogenic_simplestCubic_zero_comp_three :
    IsMonogenic ((simplestCubic 0).comp (X ^ 3)) := by
  have hirr0 := irreducible_simplestCubic_map_rat 0
  have hfac3 : (simplestCubic 0).map (Int.castRingHom (ZMod 3)) = (X - C (1 : ZMod 3)) ^ 3 := by
    simp only [simplestCubic_def, Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_mul,
      Polynomial.map_X, Polynomial.map_C, Polynomial.map_one, Int.coe_castRingHom,
      zero_add, C_0, zero_mul, sub_zero, Int.cast_ofNat]
    have h3 : (3 : ZMod 3) = 0 := rfl
    have h3p : (3 : (ZMod 3)[X]) = 0 := by rw [← C_ofNat, h3, C_0]
    rw [h3, C_0, zero_mul, sub_zero, ← sub_eq_zero]
    calc (X ^ 3 - 1 : (ZMod 3)[X]) - (X - C (1 : ZMod 3)) ^ 3
        = 3 * (X ^ 2 - X) := by rw [C_1]; ring
      _ = 0 := by rw [h3p, zero_mul]
  have hmono0 : IsMonogenic (simplestCubic 0) := by
    rw [isMonogenic_iff_index_eq_one (simplestCubic_monic 0) hirr0]
    by_contra hne1
    obtain ⟨p, hp, hpdvd⟩ := Nat.exists_prime_and_dvd hne1
    have hdiscr := discr_eq_intIndex_sq_mul_discr (simplestCubic_monic 0) hirr0
    rw [simplestCubic_discr 0] at hdiscr
    have hp2 : (p : ℤ) ^ 2 ∣ (0 ^ 2 + 3 * 0 + 9 : ℤ) ^ 2 := by
      rw [hdiscr]
      exact dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd (Int.natCast_dvd_natCast.mpr hpdvd) 2) _
    have hpdvd9 : p ∣ 9 := by
      have hp2_nat : p ^ 2 ∣ 9 ^ 2 := Int.natCast_dvd_natCast.mp hp2
      exact (Nat.pow_dvd_pow_iff (by decide : 2 ≠ 0)).mp hp2_nat
    have hp3 : p = 3 := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp
      (hp.dvd_of_dvd_pow (show p ∣ 3 ^ 2 from hpdvd9))
    subst hp3
    exact not_dvd_intIndex_of_map_eq_X_sub_C_cube Nat.prime_three (simplestCubic_monic 0) hirr0 1
      hfac3 (by simp only [simplestCubic_def, eval_sub, eval_pow, eval_X, eval_mul, eval_C,
        eval_one]; norm_num) hpdvd
  have hred : ∀ p : ℕ, p.Prime → Odd p → p ∣ 3 →
      ¬ Irreducible ((simplestCubic 0).map (Int.castRingHom (ZMod p))) := by
    intro p hp _ hp3 hirrp
    have hp_eq : p = 3 := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp hp3
    subst hp_eq
    rw [hfac3] at hirrp
    exact not_irreducible_pow (by decide : 3 ≠ 1) hirrp
  rw [isMonogenic_simplestCubic_comp_X_pow_iff 0 (by decide) hred]
  refine ⟨hmono0, fun p hp _ hp3 r hr1 hr2 ↦ ?_⟩
  have hp_eq : p = 3 := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp hp3
  subst hp_eq
  have hr_eq : r = 1 := by omega
  subst hr_eq
  refine (simplestCubic_eval_pow_prime_mod_sq_iff Nat.prime_three 0 hr1 hr2).mp ?_
  simp only [simplestCubic_def, eval_sub, eval_pow, eval_X, eval_mul, eval_C, eval_one]
  norm_num

private lemma simplestCubic_mod_13_no_root :
    ∀ y : ZMod 13, y ^ 3 - 6 * y ^ 2 - 9 * y - 1 ≠ 0 := by
  decide

/-- For any `m ≡ 6 (mod 13)`, `simplestCubic m` is irreducible modulo `13`. -/
theorem simplestCubic_irreducible_mod_13_of_modEq_six {m : ℤ} (hm : (m : ZMod 13) = 6) :
    Irreducible ((simplestCubic m).map (Int.castRingHom (ZMod 13))) := by
  have : Fact (Nat.Prime 13) := ⟨by norm_num⟩
  let π := Int.castRingHom (ZMod 13)
  have hdeg : ((simplestCubic m).map π).natDegree = 3 := by
    rw [(simplestCubic_monic m).natDegree_map, simplestCubic_natDegree]
  refine Polynomial.irreducible_of_degree_le_three_of_not_isRoot (by rw [hdeg]; decide)
    fun x hx ↦ ?_
  rw [IsRoot.def] at hx
  have hev : ((simplestCubic m).map π).eval x = x ^ 3 - 6 * x ^ 2 - 9 * x - 1 := by
    simp only [simplestCubic_def, Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_mul,
      Polynomial.map_X, Polynomial.map_C, Polynomial.map_one, eval_sub, eval_pow, eval_X,
      eval_mul, eval_C, eval_one]
    have hm' : π m = 6 := hm
    rw [hm', show π (m + 3) = 9 by rw [map_add, hm', show π 3 = 3 from rfl]; norm_num]
  rw [hev] at hx
  exact absurd hx (simplestCubic_mod_13_no_root x)

/-- Specifically, `simplestCubic 71` is irreducible modulo `13`. -/
theorem simplestCubic_71_irreducible_mod_13 :
    Irreducible ((simplestCubic 71).map (Int.castRingHom (ZMod 13))) :=
  simplestCubic_irreducible_mod_13_of_modEq_six (by decide)

/-- The polynomial `simplestCubic 71` is monogenic (`discr = 5263 ^ 2 = (19 * 277) ^ 2`). -/
theorem simplestCubic_71_isMonogenic : IsMonogenic (simplestCubic 71) := by
  have hirr := irreducible_simplestCubic_map_rat 71
  rw [isMonogenic_iff_index_eq_one (simplestCubic_monic 71) hirr]
  by_contra hne1
  obtain ⟨p, hp, hpdvd⟩ := Nat.exists_prime_and_dvd hne1
  have hdiscr := discr_eq_intIndex_sq_mul_discr (simplestCubic_monic 71) hirr
  rw [simplestCubic_discr 71] at hdiscr
  have hp2 : (p : ℤ) ^ 2 ∣ (19 * 277 : ℤ) ^ 2 := by
    rw [show (71 ^ 2 + 3 * 71 + 9 : ℤ) = 19 * 277 by norm_num] at hdiscr
    rw [hdiscr]
    exact dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd (Int.natCast_dvd_natCast.mpr hpdvd) 2) _
  have hpdvd_prod : p ∣ 19 * 277 :=
    (Nat.pow_dvd_pow_iff (by decide : 2 ≠ 0)).mp (Int.natCast_dvd_natCast.mp hp2)
  have hp19 : Nat.Prime 19 := by norm_num
  have hp277 : Nat.Prime 277 := by norm_num
  rcases hp.dvd_mul.mp hpdvd_prod with h19 | h277
  · have hpeq : p = 19 := (Nat.prime_dvd_prime_iff_eq hp hp19).mp h19
    subst hpeq
    refine not_dvd_intIndex_of_map_eq_X_sub_C_cube hp19 (simplestCubic_monic 71) hirr 11
      ?_ (by simp only [simplestCubic_def, eval_sub, eval_pow, eval_X, eval_mul, eval_C,
        eval_one]; norm_num) hpdvd
    simp only [simplestCubic_def, Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_mul,
      Polynomial.map_X, Polynomial.map_C, Polynomial.map_one, Int.coe_castRingHom]
    have h1 : ((71 : ℤ) : ZMod 19) = 3 * 11 := by decide
    have h2 : ((71 + 3 : ℤ) : ZMod 19) = -(3 * 11 ^ 2) := by decide
    have h3 : (1 : ZMod 19) = 11 ^ 3 := by decide
    rw [h1, h2, show ((11 : ℤ) : ZMod 19) = 11 by rfl,
      show (1 : (ZMod 19)[X]) = C (1 : ZMod 19) by rw [C_1], h3]
    simp only [C_mul, C_neg, C_pow, C_ofNat]
    ring
  · have hpeq : p = 277 := (Nat.prime_dvd_prime_iff_eq hp hp277).mp h277
    subst hpeq
    refine not_dvd_intIndex_of_map_eq_X_sub_C_cube hp277 (simplestCubic_monic 71) hirr 116
      ?_ (by simp only [simplestCubic_def, eval_sub, eval_pow, eval_X, eval_mul, eval_C,
        eval_one]; norm_num) hpdvd
    simp only [simplestCubic_def, Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_mul,
      Polynomial.map_X, Polynomial.map_C, Polynomial.map_one, Int.coe_castRingHom]
    have h1 : ((71 : ℤ) : ZMod 277) = 3 * 116 := by decide
    have h2 : ((71 + 3 : ℤ) : ZMod 277) = -(3 * 116 ^ 2) := by decide
    have h3 : (1 : ZMod 277) = 116 ^ 3 := by decide
    rw [h1, h2, show ((116 : ℤ) : ZMod 277) = 116 by rfl,
      show (1 : (ZMod 277)[X]) = C (1 : ZMod 277) by rw [C_1], h3]
    simp only [C_mul, C_neg, C_pow, C_ofNat]
    ring

/-- Condition (ii) of Proposition `\label{hi}` holds for `m = 71` and `p = 13`. -/
theorem simplestCubic_71_cond_ii_13 :
    ∀ r : ℕ, 1 ≤ r → r ≤ 13 - 2 →
      ((71 : ℤ) : ZMod (13 ^ 2)) ≠
        ((r : ZMod (13 ^ 2)) ^ (3 * 13) - 3 * (r : ZMod (13 ^ 2)) ^ 13 - 1) *
          ((r : ZMod (13 ^ 2)) ^ 13 * ((r : ZMod (13 ^ 2)) ^ 13 + 1))⁻¹ := by
  intro r hr1 hr2
  refine (simplestCubic_eval_pow_prime_mod_sq_iff (by norm_num) 71 hr1 hr2).mp ?_
  rw [show ((13 : ℕ) : ℤ) ^ 2 = ((169 : ℕ) : ℤ) by norm_num,
    ← ZMod.intCast_zmod_eq_zero_iff_dvd]
  simp only [simplestCubic_def, eval_sub, eval_pow, eval_X, eval_mul, eval_C, eval_one,
    Int.cast_sub, Int.cast_pow, Int.cast_mul, Int.cast_add, Int.cast_one, Int.cast_ofNat,
    Int.cast_natCast]
  interval_cases r <;> decide

/-- At `k = 13, m = 71`, `13` divides the index of `(simplestCubic 71).comp (X ^ 13)`. -/
theorem dvd_intIndex_simplestCubic_71_comp_13 :
    13 ∣ intIndex (f := (simplestCubic 71).comp (X ^ 13))
      (monic_comp_X_pow (simplestCubic_monic 71) (by decide))
      (irreducible_simplestCubic_comp_X_pow 71 (by decide)) := by
  have hp13 : Nat.Prime 13 := by norm_num
  have : Fact (Nat.Prime 13) := ⟨hp13⟩
  set g : ℤ[X] := simplestCubic 71
  have hg_mon : g.Monic := simplestCubic_monic 71
  rw [dvd_intIndex_iff_exists_mem_span_sq (monic_comp_X_pow hg_mon (by decide))
    (irreducible_simplestCubic_comp_X_pow 71 (by decide)) hp13]
  refine ⟨g, hg_mon, simplestCubic_71_irreducible_mod_13, ?_⟩
  rw [Ideal.mem_span_int_prime_monic_sq_iff hg_mon]
  refine ⟨?_, ?_⟩
  · rw [← Ideal.mem_span_int_prime_sq_monic_iff hg_mon,
      show (Ideal.span {((13 : ℕ) : ℤ[X]) ^ 2, g} : Ideal ℤ[X]) =
        Ideal.span {((169 : ℕ) : ℤ[X]), g} by
        rw [show ((13 : ℕ) : ℤ[X]) ^ 2 = ((169 : ℕ) : ℤ[X]) by norm_num],
      Ideal.mem_span_int_prime_monic_iff_dvd hg_mon]
    let π := Int.castRingHom (ZMod 169)
    let J : Ideal (ZMod 169)[X] := Ideal.span {g.map π}
    let mk : (ZMod 169)[X] →+* (ZMod 169)[X] ⧸ J := Ideal.Quotient.mk J
    let ξ : (ZMod 169)[X] ⧸ J := mk X
    rw [← Ideal.mem_span_singleton, ← Ideal.Quotient.eq_zero_iff_mem]
    have h169 : (169 : (ZMod 169)[X] ⧸ J) = 0 := by
      change ((169 : ℕ) : (ZMod 169)[X] ⧸ J) = 0
      rw [← map_natCast (mk.comp (C : ZMod 169 →+* (ZMod 169)[X])) 169,
        ZMod.natCast_self, map_zero]
    have hg_mk : mk (g.map π) = ξ ^ 3 - 71 * ξ ^ 2 - 74 * ξ - 1 := by
      simp only [g, simplestCubic_def, Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_mul,
        Polynomial.map_X, Polynomial.map_C, Polynomial.map_one, map_sub, map_pow, map_mul,
        map_one, ξ]
      push_cast
      simp [map_ofNat]
    have hξ3 : ξ ^ 3 = 71 * ξ ^ 2 + 74 * ξ + 1 := by
      have hz : mk (g.map π) = 0 :=
        Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)
      rw [hg_mk] at hz
      linear_combination hz
    have hξ4 : ξ ^ 4 = 45 * ξ ^ 2 + 16 * ξ + 71 := by
      linear_combination (ξ + 71) * hξ3 + (30 * ξ ^ 2 + 31 * ξ) * h169
    have hξ5 : ξ ^ 5 = 21 * ξ + 45 := by
      linear_combination ξ * hξ4 + 45 * hξ3 + (19 * ξ ^ 2 + 20 * ξ) * h169
    have hξ8 : ξ ^ 8 = 84 * ξ ^ 2 + 117 * ξ + 15 := by
      linear_combination ξ ^ 3 * hξ5 + 21 * hξ4 + 45 * hξ3 +
        (24 * ξ ^ 2 + 21 * ξ + 9) * h169
    have hξ13 : ξ ^ 13 = -ξ ^ 2 + 71 * ξ + 73 := by
      linear_combination ξ ^ 8 * hξ5 + (21 * ξ + 45) * hξ8 + 74 * hξ3 +
        (10 * ξ ^ 3 + 68 * ξ ^ 2 + 65 * ξ + 4) * h169
    have hR2 : (-ξ ^ 2 + 71 * ξ + 73) ^ 2 = 97 * ξ ^ 2 + 43 * ξ + 19 := by
      linear_combination hξ4 - 142 * hξ3 + (-31 * ξ ^ 2 - ξ + 31) * h169
    have hR3 : (-ξ ^ 2 + 71 * ξ + 73) ^ 3 = 53 * ξ ^ 2 + 26 * ξ + 161 := by
      linear_combination (-ξ ^ 2 + 71 * ξ + 73) * hR2 - 97 * hξ4 + 6844 * hξ3 +
        (2909 * ξ ^ 2 + 3014 * ξ + 7) * h169
    have hcomp_mk : mk ((g.comp (X ^ 13)).map π) =
        (ξ ^ 13) ^ 3 - 71 * (ξ ^ 13) ^ 2 - 74 * (ξ ^ 13) - 1 := by
      simp only [g, simplestCubic_def, sub_comp, mul_comp, pow_comp, X_comp, C_comp, one_comp,
        Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_mul, Polynomial.map_X,
        Polynomial.map_C, Polynomial.map_one, map_sub, map_pow, map_mul, map_one, ξ]
      push_cast
      simp [map_ofNat]
    rw [hcomp_mk, hξ13, hR3, hR2]
    linear_combination (-40 * ξ ^ 2 - 49 * ξ - 39) * h169
  · rw [map_zmod_comp_X_pow_prime]
    exact pow_dvd_pow _ (by decide)

/-- Consequently, `(simplestCubic 71).comp (X ^ 13)` is not monogenic, showing that the modular
reducibility hypothesis in Proposition `\label{hi}` cannot be dropped. -/
theorem not_isMonogenic_simplestCubic_71_comp_13 :
    ¬ IsMonogenic ((simplestCubic 71).comp (X ^ 13)) := by
  intro hmono
  have hidx := isMonogenic_iff_index_eq_one
    (monic_comp_X_pow (simplestCubic_monic 71) (by decide))
    (irreducible_simplestCubic_comp_X_pow 71 (by decide)) |>.mp hmono
  have hdvd := dvd_intIndex_simplestCubic_71_comp_13
  rw [hidx] at hdvd
  exact (by decide : ¬ 13 ∣ 1) hdvd

end WitnessesAndRemark

end Papers.arxiv_2404_17351

end
