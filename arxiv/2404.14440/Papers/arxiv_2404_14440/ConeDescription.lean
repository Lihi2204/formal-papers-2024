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

public import Papers.arxiv_2404_14440.FaceDimension

import Mathlib.Algebra.MvPolynomial.Funext

/-!
# Explicit Cone Description of the Face $T_{a,b}$ and SOS-Convexity

This module formalizes Section 3.2 (`\subsection{Cone Description}`) of Amir Ali Ahmadi,
Grigoriy Blekherman, and Pablo A. Parrilo, *Convex Ternary Quartics Are SOS-Convex*
(`arXiv:2404.14440`, `ternary_quartics_sosconvex.tex`), inside
namespace `Papers.arxiv_2404_14440`:

1. **Basis and cone $S_{a,b}$**: explicit quintuple `tabBasis` (`q₁..q₅`) and its homogeneous
   submodule lift `tabBasisSub`, proof of linear independence `tabBasisSub_linearIndependent` for
   `a ≠ 0`, `b ≠ 0`, basis identity `span_tabBasisSub_eq_subspaceL`, the domain-guarded
   coefficient predicate `IsConeSabCoeff`, and the cone `coneSab`.
2. **Gram matrix and SOS-convexity of $S_{a,b}$**: the bilinear
   basis `sabBilin` (`s₁..s₅`), the corrected symmetric Gram matrix `sabGramMatrix` (fixing the
   printed `(0, 4)`/`(4, 0)` typo `2 α₅ c` to `2 α₅ c⁻¹`), the exact Gram identity
   `hessianForm_linearComb_tabBasis_eq_gram`, the compiling counterexample
   `erratum_matrix_M_counterexample`, and a purely algebraic sum-of-squares proof of
   `isSOSConvex_of_mem_coneSab` without eigenvalue continuity.
3. **Repaired nontrivial zero lemma and boundary
   counterexamples**: sharp non-degenerate existence `exists_nontrivial_zero_hessianForm` when
   `b⁴/α₀ + a⁴/α₁ ≠ b⁴/α₂ + a⁴/α₃` and `b⁴/α₀ + b⁴/α₂ ≠ a⁴/α₁ + a⁴/α₃`, together with the two
   compiling boundary counterexamples `erratum_nontrivial_zero_counterexample_D_zero` and
   `erratum_nontrivial_zero_counterexample_denom_zero` showing both non-degeneracy hypotheses are
   necessary.
4. **Unconditional cone description**: proof of
   `faceTab_eq_coneSab` (`T_{a,b} = S_{a,b}`) for all `a ≠ 0`, `b ≠ 0` — closing both degenerate
   cases via explicit asymptotic families — yielding `isSOSConvex_of_mem_faceTab`,
   `faceTab_le_sosConvexFormCone`, and concrete `[Nontrivial]` positive and negative witnesses.

## Main declarations

* `Papers.arxiv_2404_14440.tabBasis`, `Papers.arxiv_2404_14440.tabBasisSub`,
  `Papers.arxiv_2404_14440.tabBasisSub_linearIndependent`,
  `Papers.arxiv_2404_14440.span_tabBasisSub_eq_subspaceL`,
  `Papers.arxiv_2404_14440.IsConeSabCoeff`, `Papers.arxiv_2404_14440.coneSab`.
* `Papers.arxiv_2404_14440.sabBilin`, `Papers.arxiv_2404_14440.sabGramMatrix`,
  `Papers.arxiv_2404_14440.hessianForm_linearComb_tabBasis_eq_gram`,
  `Papers.arxiv_2404_14440.erratum_matrix_M_counterexample`,
  `Papers.arxiv_2404_14440.isSOSConvex_of_mem_coneSab`.
* `Papers.arxiv_2404_14440.exists_nontrivial_zero_hessianForm`,
  `Papers.arxiv_2404_14440.erratum_nontrivial_zero_counterexample_D_zero`,
  `Papers.arxiv_2404_14440.erratum_nontrivial_zero_counterexample_denom_zero`.
* `Papers.arxiv_2404_14440.faceTab_eq_coneSab`,
  `Papers.arxiv_2404_14440.isSOSConvex_of_mem_faceTab`,
  `Papers.arxiv_2404_14440.faceTab_le_sosConvexFormCone`.

## Source correspondence

* Section 3.2 (`ternary_quartics_sosconvex.tex`, lines 1067–1262):
  - Generators $q_1, \dots, q_5$ (lines 1069–1071) and cone $S_{a,b}$ (lines 1089–1094):
    `tabBasis`, `tabBasisSub`, `IsConeSabCoeff`, `coneSab`.
  - Bilinear forms $s_1, \dots, s_5$ (`\label{EQN Definition s_i}`, lines 1112–1114) and Gram
    matrix $M$ (`\label{EQN Matrix M}`, lines 1119–1126): `sabBilin`, `sabGramMatrix`,
    `hessianForm_linearComb_tabBasis_eq_gram`.
  - `\label{lem:Sa,b.sos-convex}` (lines 1096–1154): `isSOSConvex_of_mem_coneSab`.
  - `\label{LEMMA Nontrivial Zero}` (lines 1164–1201): `exists_nontrivial_zero_hessianForm`
    (repaired).
  - `\label{THM Cone Desc}` (lines 1076–1083, 1205–1261): `faceTab_eq_coneSab`,
    `isSOSConvex_of_mem_faceTab`, `faceTab_le_sosConvexFormCone`.

## Formalization Notes

* Line 1120 and line 1124: the `(0, 4)` and `(4, 0)` entries of `M` are
  printed as `2 α₅ c` instead of `2 α₅ c⁻¹` (with `c = a / b`). `sabGramMatrix` corrects these
  entries to `2 * α 4 * c⁻¹`, and `erratum_matrix_M_counterexample` exhibits concrete witnesses
  where the printed matrix fails `sᵀ M_printed s = h_p` and `M_printed *ᵥ v = 0`.
* Lines 1164–1201: omits the sharp non-degeneracy hypotheses
  `b⁴ / α₀ + a⁴ / α₁ ≠ b⁴ / α₂ + a⁴ / α₃` and `b⁴ / α₀ + b⁴ / α₂ ≠ a⁴ / α₁ + a⁴ / α₃`.
  `erratum_nontrivial_zero_counterexample_D_zero` (`α = ![1, 1, 2, 2, -4/3]`, `a = b = 1`) and
  `erratum_nontrivial_zero_counterexample_denom_zero` (`α = ![1, 2, 1, 2, -4/3]`, `a = b = 1`) show
  both conditions are indispensable; `exists_nontrivial_zero_hessianForm` proves the repaired
  claim under both conditions, and `faceTab_eq_coneSab` repairs `\label{THM Cone Desc}`
  unconditionally via asymptotic boundary sequences in both degenerate regimes.
-/

@[expose] public section

open MvPolynomial Optimization.SumOfSquares
open scoped Matrix

namespace Papers.arxiv_2404_14440

/-! ### Section 1: Generators, Subspace Basis, and Cone $S_{a,b}$ -/

section GeneratorsAndCone

/-- The five generating ternary quartic forms `q₀, ..., q₄` spanning `subspaceL a b`:
`X 0 ^ 4`, `X 1 ^ 4`, `(X 0 - a X 2) ^ 4`, `(X 1 - b X 2) ^ 4`, and
`X 2 ^ 2 * (b X 0 - a X 1) ^ 2`. -/
noncomputable def tabBasis (a b : ℝ) : Fin 5 → MvPolynomial (Fin 3) ℝ :=
  ![X 0 ^ 4, X 1 ^ 4, (X 0 - C a * X 2) ^ 4, (X 1 - C b * X 2) ^ 4,
    X 2 ^ 2 * (C b * X 0 - C a * X 1) ^ 2]

/-- Definitional formula for `Papers.arxiv_2404_14440.tabBasis`. -/
theorem tabBasis_def (a b : ℝ) :
    tabBasis a b =
      ![X 0 ^ 4, X 1 ^ 4, (X 0 - C a * X 2) ^ 4, (X 1 - C b * X 2) ^ 4,
        X 2 ^ 2 * (C b * X 0 - C a * X 1) ^ 2] :=
  rfl

/-- Evaluation of `tabBasis` at index `0`. -/
@[simp, grind =] theorem tabBasis_zero (a b : ℝ) : tabBasis a b 0 = X 0 ^ 4 := rfl

/-- Evaluation of `tabBasis` at index `1`. -/
@[simp, grind =] theorem tabBasis_one (a b : ℝ) : tabBasis a b 1 = X 1 ^ 4 := rfl

/-- Evaluation of `tabBasis` at index `2`. -/
@[simp, grind =]
theorem tabBasis_two (a b : ℝ) : tabBasis a b 2 = (X 0 - C a * X 2) ^ 4 := rfl

/-- Evaluation of `tabBasis` at index `3`. -/
@[simp, grind =]
theorem tabBasis_three (a b : ℝ) : tabBasis a b 3 = (X 1 - C b * X 2) ^ 4 := rfl

/-- Evaluation of `tabBasis` at index `4`. -/
@[simp, grind =]
theorem tabBasis_four (a b : ℝ) :
    tabBasis a b 4 = X 2 ^ 2 * (C b * X 0 - C a * X 1) ^ 2 := rfl

/-- Every generator `tabBasis a b i` is homogeneous of degree `4`. -/
theorem tabBasis_isHomogeneous (a b : ℝ) (i : Fin 5) : (tabBasis a b i).IsHomogeneous 4 := by
  have hx0 := isHomogeneous_X ℝ (0 : Fin 3)
  have hx1 := isHomogeneous_X ℝ (1 : Fin 3)
  have hx2 := isHomogeneous_X ℝ (2 : Fin 3)
  fin_cases i
  · exact hx0.pow 4
  · exact hx1.pow 4
  · exact (hx0.sub (hx2.C_mul a)).pow 4
  · exact (hx1.sub (hx2.C_mul b)).pow 4
  · exact (hx2.pow 2).mul (((hx0.C_mul b).sub (hx1.C_mul a)).pow 2)

/-- The generators `tabBasis a b i` bundled in `MvPolynomial.homogeneousSubmodule (Fin 3) ℝ 4`. -/
noncomputable def tabBasisSub (a b : ℝ) :
    Fin 5 → MvPolynomial.homogeneousSubmodule (Fin 3) ℝ 4 :=
  fun i ↦ ⟨tabBasis a b i, tabBasis_isHomogeneous a b i⟩

/-- Definitional formula for `Papers.arxiv_2404_14440.tabBasisSub`. -/
theorem tabBasisSub_def (a b : ℝ) :
    tabBasisSub a b = fun i ↦ ⟨tabBasis a b i, tabBasis_isHomogeneous a b i⟩ := rfl

/-- Coercion of `tabBasisSub a b i` to `MvPolynomial (Fin 3) ℝ`. -/
@[simp, grind =]
theorem coe_tabBasisSub (a b : ℝ) (i : Fin 5) : (tabBasisSub a b i).1 = tabBasis a b i := rfl

/-- When `a ≠ 0` and `b ≠ 0`, the five forms `tabBasisSub a b` are linearly independent. -/
theorem tabBasisSub_linearIndependent {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) :
    LinearIndependent ℝ (tabBasisSub a b) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have hev : ∀ x₀ x₁ x₂ : ℝ,
      c 0 * x₀ ^ 4 + c 1 * x₁ ^ 4 + c 2 * (x₀ - a * x₂) ^ 4 + c 3 * (x₁ - b * x₂) ^ 4 +
        c 4 * (x₂ ^ 2 * (b * x₀ - a * x₁) ^ 2) = 0 := fun x₀ x₁ x₂ ↦ by
    have h0 := congrArg (fun g : MvPolynomial.homogeneousSubmodule (Fin 3) ℝ 4 ↦
      eval ![x₀, x₁, x₂] g.1) hc
    simp only [Fin.sum_univ_five, Submodule.coe_add, Submodule.coe_smul_of_tower,
      Submodule.coe_zero, map_add, smul_eq_C_mul, map_mul, eval_C, map_zero, coe_tabBasisSub,
      tabBasis_zero, tabBasis_one, tabBasis_two, tabBasis_three, tabBasis_four, map_pow, map_sub,
      eval_X, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h0
    exact h0
  have ha0 := hev a 0 1; have ham := hev (-a) 0 1
  have hc2 : c 2 = 0 := (mul_eq_zero.mp (by linear_combination ham - ha0 :
    16 * a ^ 4 * c 2 = 0)).resolve_left (mul_ne_zero (by norm_num) (pow_ne_zero 4 ha))
  have hc0 : c 0 = 0 := by have h100 := hev 1 0 0; rw [hc2] at h100; linarith
  have hb0 := hev 0 b 1; have hbm := hev 0 (-b) 1
  have hc3 : c 3 = 0 := (mul_eq_zero.mp (by linear_combination hbm - hb0 :
    16 * b ^ 4 * c 3 = 0)).resolve_left (mul_ne_zero (by norm_num) (pow_ne_zero 4 hb))
  have hc1 : c 1 = 0 := by have h010 := hev 0 1 0; rw [hc3] at h010; linarith
  have hc4 : c 4 = 0 := by
    rw [hc0, hc2, hc3] at ha0
    exact (mul_eq_zero.mp (by linear_combination ha0 : a ^ 2 * b ^ 2 * c 4 = 0)).resolve_left
      (mul_ne_zero (pow_ne_zero 2 ha) (pow_ne_zero 2 hb))
  intro i; fin_cases i <;> assumption

private lemma eval_pderiv_fourthPower (u₀ u₁ u₂ : ℝ) (i j : Fin 3) (x : Fin 3 → ℝ) :
    eval x (pderiv i (pderiv j ((C u₀ * X 0 + C u₁ * X 1 + C u₂ * X 2) ^ 4))) =
      12 * (u₀ * x 0 + u₁ * x 1 + u₂ * x 2) ^ 2 * (![u₀, u₁, u₂] i) * (![u₀, u₁, u₂] j) := by
  let l : MvPolynomial (Fin 3) ℝ := C u₀ * X 0 + C u₁ * X 1 + C u₂ * X 2
  have hl : ∀ k : Fin 3, pderiv k l = C (![u₀, u₁, u₂] k) := fun k ↦ by
    fin_cases k <;> simp [l, pderiv_X]
  have h1 : pderiv j (l ^ 4) = C (4 * ![u₀, u₁, u₂] j) * l ^ 3 := by
    rw [pderiv_pow, hl j, show (4 - 1 : ℕ) = 3 by rfl, Nat.cast_ofNat, map_mul, map_ofNat]; ring
  have h2 : pderiv i (pderiv j (l ^ 4)) =
      C (12 * ![u₀, u₁, u₂] i * ![u₀, u₁, u₂] j) * l ^ 2 := by
    rw [h1, pderiv_C_mul, pderiv_pow, hl i, show (3 - 1 : ℕ) = 2 by rfl, Nat.cast_ofNat]
    simp only [map_mul, map_ofNat]; ring
  change eval x (pderiv i (pderiv j (l ^ 4))) = _
  rw [h2, map_mul, eval_C, map_pow, show eval x l = u₀ * x 0 + u₁ * x 1 + u₂ * x 2 by simp [l]]
  ring

private lemma fourthPower_mem_subspaceL (u₀ u₁ u₂ : ℝ) (h01 : u₀ = 0 ∨ u₁ = 0)
    {a b : ℝ} (h2d : u₂ = 0 ∨ u₀ * a + u₁ * b + u₂ = 0)
    {g : MvPolynomial.homogeneousSubmodule (Fin 3) ℝ 4}
    (hg : g.1 = (C u₀ * X 0 + C u₁ * X 1 + C u₂ * X 2) ^ 4) :
    g ∈ subspaceL a b := by
  have hmul : ∀ z w : Fin 3 → ℝ, (u₀ * z 0 + u₁ * z 1 + u₂ * z 2) *
      (u₀ * w 0 + u₁ * w 1 + u₂ * w 2) = 0 →
      ((hessianMatrix g.1).map (eval z)) *ᵥ w = 0 := fun z w hzw ↦ by
    ext i
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, hessianMatrix_apply, Pi.zero_apply,
      hg, eval_pderiv_fourthPower]
    have hsum : ∑ j : Fin 3,
        12 * (u₀ * z 0 + u₁ * z 1 + u₂ * z 2) ^ 2 * ![u₀, u₁, u₂] i * ![u₀, u₁, u₂] j * w j =
        12 * (u₀ * z 0 + u₁ * z 1 + u₂ * z 2) *
          ((u₀ * z 0 + u₁ * z 1 + u₂ * z 2) * (u₀ * w 0 + u₁ * w 1 + u₂ * w 2)) *
          ![u₀, u₁, u₂] i := by
      simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      ring
    rw [hsum, hzw, mul_zero, zero_mul]
  rw [mem_subspaceL_iff, mem_subspaceU1_iff]
  refine ⟨⟨hmul _ _ ?_, hmul _ _ ?_⟩, hmul _ _ ?_, hmul _ _ ?_⟩
  · rcases h01 with rfl | rfl <;> simp
  · rcases h01 with rfl | rfl <;> simp
  · rcases h2d with rfl | hd; · simp
    · simp only [Fin.isValue, Pi.single_apply, ↓reduceIte, mul_one,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; rw [hd, mul_zero]
  · rcases h2d with rfl | hd; · simp
    · simp only [Fin.isValue, Pi.single_apply, ↓reduceIte, mul_one,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; rw [hd, zero_mul]

private lemma eval_pderiv2_tabBasis_four (a b : ℝ) (i j : Fin 3) (x : Fin 3 → ℝ) :
    eval x (pderiv i (pderiv j (tabBasis a b 4))) =
      match i, j with
      | 0, 0 => 2 * b ^ 2 * x 2 ^ 2 | 0, 1 => -(2 * a * b * x 2 ^ 2)
      | 1, 0 => -(2 * a * b * x 2 ^ 2) | 1, 1 => 2 * a ^ 2 * x 2 ^ 2
      | 0, 2 => 4 * b * x 2 * (b * x 0 - a * x 1) | 2, 0 => 4 * b * x 2 * (b * x 0 - a * x 1)
      | 1, 2 => -(4 * a * x 2 * (b * x 0 - a * x 1))
      | 2, 1 => -(4 * a * x 2 * (b * x 0 - a * x 1)) | 2, 2 => 2 * (b * x 0 - a * x 1) ^ 2 := by
  let L : MvPolynomial (Fin 3) ℝ := C b * X 0 - C a * X 1
  have hL : pderiv 0 L = C b ∧ pderiv 1 L = -C a ∧ pderiv 2 L = 0 := by
    refine ⟨?_, ?_, ?_⟩ <;> simp [L, pderiv_X]
  have hq : tabBasis a b 4 = X 2 ^ 2 * L ^ 2 := rfl
  have hp0 : pderiv 0 (tabBasis a b 4) = C (2 * b) * X 2 ^ 2 * L := by
    rw [hq, pderiv_mul, pderiv_pow, pderiv_pow, pderiv_X, hL.1]; simp [map_mul, map_ofNat]; ring
  have hp1 : pderiv 1 (tabBasis a b 4) = C (-(2 * a)) * X 2 ^ 2 * L := by
    rw [hq, pderiv_mul, pderiv_pow, pderiv_pow, pderiv_X, hL.2.1]
    simp [map_neg, map_mul, map_ofNat]; ring
  have hp2 : pderiv 2 (tabBasis a b 4) = C 2 * X 2 * L ^ 2 := by
    rw [hq, pderiv_mul, pderiv_pow, pderiv_pow, pderiv_X, hL.2.2]; simp [map_ofNat]
  have hevL : eval x L = b * x 0 - a * x 1 := by simp [L]
  rcases (by fin_cases j <;> simp : j = 0 ∨ j = 1 ∨ j = 2) with rfl | rfl | rfl
  · rw [hp0]; rcases (by fin_cases i <;> simp : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl <;>
      simp [hL, hevL] <;> ring
  · rw [hp1]; rcases (by fin_cases i <;> simp : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl <;>
      simp [hL, hevL] <;> ring
  · rw [hp2]; rcases (by fin_cases i <;> simp : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl <;>
      simp [hL, hevL] <;> ring

private lemma tabBasisSub_four_mem_subspaceL (a b : ℝ) : tabBasisSub a b 4 ∈ subspaceL a b := by
  have hcoeff : ∀ e : Fin 3 →₀ ℕ, e 2 ≤ 1 → (tabBasis a b 4).coeff e = 0 := fun e he ↦ by
    rw [tabBasis_four, X_pow_eq_monomial, coeff_monomial_mul']
    split_ifs with h
    · exact absurd (le_trans (by simp : (2 : ℕ) ≤ Finsupp.single (2 : Fin 3) 2 2) (h 2))
        (by omega)
    · rfl
  have hu1 : tabBasisSub a b 4 ∈ subspaceU1 := by
    rw [mem_subspaceU1_iff_coeff_eq_zero]
    exact ⟨hcoeff _ (by simp), hcoeff _ (by simp), hcoeff _ (by simp),
      hcoeff _ (by simp), hcoeff _ (by simp)⟩
  have h02 : (0 : Fin 3) ≠ 2 := by decide
  have h12 : (1 : Fin 3) ≠ 2 := by decide
  rw [mem_subspaceL_iff]
  refine ⟨hu1, ?_, ?_⟩ <;> ext i <;>
    rcases (by fin_cases i <;> simp : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl <;>
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, hessianMatrix_apply, coe_tabBasisSub,
      Fin.sum_univ_three, eval_pderiv2_tabBasis_four, Pi.single_apply, Fin.isValue, h02, h12,
      ↓reduceIte, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, mul_zero, mul_one,
      add_zero, zero_add, Pi.zero_apply] <;>
    ring

/-- Every basis generator `tabBasisSub a b i` lies in `subspaceL a b`. -/
theorem tabBasisSub_mem_subspaceL (a b : ℝ) (i : Fin 5) : tabBasisSub a b i ∈ subspaceL a b := by
  fin_cases i <;> dsimp
  · exact fourthPower_mem_subspaceL 1 0 0 (Or.inr rfl) (Or.inl rfl)
      (by simp only [coe_tabBasisSub, tabBasis_zero, map_one, map_zero, one_mul, zero_mul,
        add_zero])
  · exact fourthPower_mem_subspaceL 0 1 0 (Or.inl rfl) (Or.inl rfl)
      (by simp only [coe_tabBasisSub, tabBasis_one, map_one, map_zero, one_mul, zero_mul,
        zero_add, add_zero])
  · exact fourthPower_mem_subspaceL 1 0 (-a) (Or.inr rfl) (Or.inr (by ring))
      (by simp [coe_tabBasisSub, tabBasis_two, sub_eq_add_neg])
  · exact fourthPower_mem_subspaceL 0 1 (-b) (Or.inl rfl) (Or.inr (by ring))
      (by simp [coe_tabBasisSub, tabBasis_three, sub_eq_add_neg])
  · exact tabBasisSub_four_mem_subspaceL a b

/-- For `a ≠ 0` and `b ≠ 0`, the five generators `tabBasisSub a b` span `subspaceL a b`. -/
theorem span_tabBasisSub_eq_subspaceL {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) :
    Submodule.span ℝ (Set.range (tabBasisSub a b)) = subspaceL a b := by
  have hfin : FiniteDimensional ℝ (subspaceL a b) :=
    FiniteDimensional.of_finrank_pos (by rw [finrank_subspaceL (Or.inl ha)]; omega)
  refine Submodule.eq_of_le_of_finrank_eq ?_ ?_
  · refine Submodule.span_le.mpr ?_
    rintro _ ⟨i, rfl⟩
    exact tabBasisSub_mem_subspaceL a b i
  · rw [finrank_span_eq_card (tabBasisSub_linearIndependent ha hb), Fintype.card_fin,
      finrank_subspaceL (Or.inl ha)]

/-- Any element of `subspaceL a b` (`a ≠ 0, b ≠ 0`) is a linear combination of `tabBasisSub a b`. -/
theorem exists_coeff_eq_of_mem_subspaceL {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0)
    {g : MvPolynomial.homogeneousSubmodule (Fin 3) ℝ 4} (hg : g ∈ subspaceL a b) :
    ∃ α : Fin 5 → ℝ, g = ∑ i : Fin 5, α i • tabBasisSub a b i := by
  rw [← span_tabBasisSub_eq_subspaceL ha hb, Submodule.mem_span_range_iff_exists_fun] at hg
  obtain ⟨α, rfl⟩ := hg
  exact ⟨α, rfl⟩

/-- Domain-guarded defining inequality for coefficients `α : Fin 5 → ℝ` of a form in `S_{a,b}`. -/
def IsConeSabCoeff (a b : ℝ) (α : Fin 5 → ℝ) : Prop :=
  let _ := Classical.propDecidable
  (∀ i : Fin 4, 0 ≤ α i.castSucc) ∧ α 4 ≤ 0 ∧
    if ∃ i : Fin 4, α i.castSucc = 0 then α 4 = 0
    else -(4 * a ^ 2 * b ^ 2) ≤
      α 4 * (b ^ 4 / α 0 + a ^ 4 / α 1 + b ^ 4 / α 2 + a ^ 4 / α 3)

/-- Definitional formula for `Papers.arxiv_2404_14440.IsConeSabCoeff`. -/
theorem isConeSabCoeff_def (a b : ℝ) (α : Fin 5 → ℝ) :
    IsConeSabCoeff a b α =
      let _ := Classical.propDecidable
      ((∀ i : Fin 4, 0 ≤ α i.castSucc) ∧ α 4 ≤ 0 ∧
        if ∃ i : Fin 4, α i.castSucc = 0 then α 4 = 0
        else -(4 * a ^ 2 * b ^ 2) ≤
          α 4 * (b ^ 4 / α 0 + a ^ 4 / α 1 + b ^ 4 / α 2 + a ^ 4 / α 3)) := rfl

/-- Characterization of `IsConeSabCoeff` without `Decidable` case splitting. -/
@[simp, grind =]
theorem isConeSabCoeff_iff (a b : ℝ) (α : Fin 5 → ℝ) :
    IsConeSabCoeff a b α ↔
      (∀ i : Fin 4, 0 ≤ α i.castSucc) ∧ α 4 ≤ 0 ∧
        (∀ i : Fin 4, α i.castSucc = 0 → α 4 = 0) ∧
        ((∀ i : Fin 4, 0 < α i.castSucc) →
          -(4 * a ^ 2 * b ^ 2) ≤
            α 4 * (b ^ 4 / α 0 + a ^ 4 / α 1 + b ^ 4 / α 2 + a ^ 4 / α 3)) := by
  classical
  simp only [isConeSabCoeff_def]
  constructor
  · rintro ⟨hnn, h4, hite⟩
    refine ⟨hnn, h4, fun i hi ↦ ?_, fun hpos ↦ ?_⟩
    · split_ifs at hite with hex; · exact hite
      · exact absurd ⟨i, hi⟩ hex
    · split_ifs at hite with hex; · obtain ⟨i, hi⟩ := hex; exact absurd hi (hpos i).ne'
      · exact hite
  · rintro ⟨hnn, h4, hz, hpos⟩; refine ⟨hnn, h4, ?_⟩
    split_ifs with hex
    · obtain ⟨i, hi⟩ := hex; exact hz i hi
    · exact hpos fun i ↦ lt_of_le_of_ne (hnn i) (fun hi ↦ hex ⟨i, hi.symm⟩)

/-- Simplified characterization of `IsConeSabCoeff` when `α₀, ..., α₃` are strictly positive. -/
theorem isConeSabCoeff_pos_iff {a b : ℝ} {α : Fin 5 → ℝ} (hpos : ∀ i : Fin 4, 0 < α i.castSucc) :
    IsConeSabCoeff a b α ↔
      α 4 ≤ 0 ∧
        -(4 * a ^ 2 * b ^ 2) ≤
          α 4 * (b ^ 4 / α 0 + a ^ 4 / α 1 + b ^ 4 / α 2 + a ^ 4 / α 3) := by
  rw [isConeSabCoeff_iff]
  exact ⟨fun ⟨_, h4, _, hbd⟩ ↦ ⟨h4, hbd hpos⟩,
    fun ⟨h4, hbd⟩ ↦ ⟨fun i ↦ (hpos i).le, h4, fun i hi ↦ absurd hi (hpos i).ne', fun _ ↦ hbd⟩⟩

/-- The zero coefficient vector satisfies `IsConeSabCoeff a b`. -/
theorem isConeSabCoeff_zero (a b : ℝ) : IsConeSabCoeff a b 0 := by simp

/-- Nonnegative scaling preserves `IsConeSabCoeff a b`. -/
theorem isConeSabCoeff_smul {a b c : ℝ} (hc : 0 ≤ c) {α : Fin 5 → ℝ}
    (hα : IsConeSabCoeff a b α) : IsConeSabCoeff a b (c • α) := by
  rw [isConeSabCoeff_iff] at hα ⊢
  obtain ⟨hnn, h4, hz, hbd⟩ := hα
  refine ⟨fun i ↦ mul_nonneg hc (hnn i), mul_nonpos_of_nonneg_of_nonpos hc h4, fun i hi ↦ ?_,
    fun hpos ↦ ?_⟩
  · rcases hc.eq_or_lt with rfl | hcpos; · simp
    · simp only [Pi.smul_apply, smul_eq_mul, mul_eq_zero, hcpos.ne', false_or] at hi
      simp [hz i hi]
  · have hcpos : 0 < c := lt_of_le_of_ne hc fun h ↦ by simpa [← h] using hpos 0
    have hpos' : ∀ i : Fin 4, 0 < α i.castSucc := fun i ↦
      (mul_pos_iff_of_pos_left hcpos).mp (hpos i)
    rw [show (c • α) 4 * (b ^ 4 / (c • α) 0 + a ^ 4 / (c • α) 1 +
          b ^ 4 / (c • α) 2 + a ^ 4 / (c • α) 3) =
        α 4 * (b ^ 4 / α 0 + a ^ 4 / α 1 + b ^ 4 / α 2 + a ^ 4 / α 3) by
      simp only [Pi.smul_apply, smul_eq_mul]; field_simp [hcpos.ne']]
    exact hbd hpos'

/-- The explicit cone $S_{a,b}$ of ternary quartic forms `∑ i, α i • tabBasisSub a b i`
satisfying `IsConeSabCoeff a b α`. -/
noncomputable def coneSab (a b : ℝ) :
    Set (MvPolynomial.homogeneousSubmodule (Fin 3) ℝ 4) :=
  {p | ∃ α : Fin 5 → ℝ, IsConeSabCoeff a b α ∧ p = ∑ i : Fin 5, α i • tabBasisSub a b i}

/-- Definitional formula for `Papers.arxiv_2404_14440.coneSab`. -/
theorem coneSab_def (a b : ℝ) :
    coneSab a b =
      {p | ∃ α : Fin 5 → ℝ, IsConeSabCoeff a b α ∧ p = ∑ i : Fin 5, α i • tabBasisSub a b i} :=
  rfl

/-- Membership characterization for `Papers.arxiv_2404_14440.coneSab`. -/
@[simp, grind =]
theorem mem_coneSab_iff {a b : ℝ} {p : MvPolynomial.homogeneousSubmodule (Fin 3) ℝ 4} :
    p ∈ coneSab a b ↔
      ∃ α : Fin 5 → ℝ, IsConeSabCoeff a b α ∧ p = ∑ i : Fin 5, α i • tabBasisSub a b i :=
  Iff.rfl

end GeneratorsAndCone

/-! ### Section 2: Bilinear Basis, Gram Matrix $M$, and SOS-Convexity (`lem:Sa,b.sos-convex`) -/

section GramAndSOSConvexity

/-- The five bilinear forms `s₀, ..., s₄` in
`MvPolynomial (Fin 3 ⊕ Fin 3) ℝ`:
`x₀ y₀`, `x₁ y₁`, `(x₀ - a x₂)(y₀ - a y₂)`, `(x₁ - b x₂)(y₁ - b y₂)`, and `x₂ (b y₀ - a y₁)`. -/
noncomputable def sabBilin (a b : ℝ) : Fin 5 → MvPolynomial (Fin 3 ⊕ Fin 3) ℝ :=
  ![X (Sum.inl 0) * X (Sum.inr 0),
    X (Sum.inl 1) * X (Sum.inr 1),
    (X (Sum.inl 0) - C a * X (Sum.inl 2)) * (X (Sum.inr 0) - C a * X (Sum.inr 2)),
    (X (Sum.inl 1) - C b * X (Sum.inl 2)) * (X (Sum.inr 1) - C b * X (Sum.inr 2)),
    X (Sum.inl 2) * (C b * X (Sum.inr 0) - C a * X (Sum.inr 1))]

/-- Definitional formula for `Papers.arxiv_2404_14440.sabBilin`. -/
theorem sabBilin_def (a b : ℝ) :
    sabBilin a b =
      ![X (Sum.inl 0) * X (Sum.inr 0), X (Sum.inl 1) * X (Sum.inr 1),
        (X (Sum.inl 0) - C a * X (Sum.inl 2)) * (X (Sum.inr 0) - C a * X (Sum.inr 2)),
        (X (Sum.inl 1) - C b * X (Sum.inl 2)) * (X (Sum.inr 1) - C b * X (Sum.inr 2)),
        X (Sum.inl 2) * (C b * X (Sum.inr 0) - C a * X (Sum.inr 1))] := rfl

/-- Evaluation of `sabBilin` at index `0`. -/
@[simp, grind =]
theorem sabBilin_zero (a b : ℝ) : sabBilin a b 0 = X (Sum.inl 0) * X (Sum.inr 0) := rfl

/-- Evaluation of `sabBilin` at index `1`. -/
@[simp, grind =]
theorem sabBilin_one (a b : ℝ) : sabBilin a b 1 = X (Sum.inl 1) * X (Sum.inr 1) := rfl

/-- Evaluation of `sabBilin` at index `2`. -/
@[simp, grind =]
theorem sabBilin_two (a b : ℝ) :
    sabBilin a b 2 =
      (X (Sum.inl 0) - C a * X (Sum.inl 2)) * (X (Sum.inr 0) - C a * X (Sum.inr 2)) := rfl

/-- Evaluation of `sabBilin` at index `3`. -/
@[simp, grind =]
theorem sabBilin_three (a b : ℝ) :
    sabBilin a b 3 =
      (X (Sum.inl 1) - C b * X (Sum.inl 2)) * (X (Sum.inr 1) - C b * X (Sum.inr 2)) := rfl

/-- Evaluation of `sabBilin` at index `4`. -/
@[simp, grind =]
theorem sabBilin_four (a b : ℝ) :
    sabBilin a b 4 = X (Sum.inl 2) * (C b * X (Sum.inr 0) - C a * X (Sum.inr 1)) := rfl

private lemma eval_sabBilin_apply (a b : ℝ) (x y : Fin 3 → ℝ) (i : Fin 5) :
    eval (Sum.elim x y) (sabBilin a b i) =
      ![x 0 * y 0, x 1 * y 1, (x 0 - a * x 2) * (y 0 - a * y 2),
        (x 1 - b * x 2) * (y 1 - b * y 2), x 2 * (b * y 0 - a * y 1)] i := by
  fin_cases i <;> simp

/-- Every bilinear form `sabBilin a b i` vanishes at `u₁ = (e₀, e₁)`. -/
theorem eval_sabBilin_u1 (a b : ℝ) (i : Fin 5) :
    eval (Sum.elim (Pi.single 0 1) (Pi.single 1 1)) (sabBilin a b i) = 0 := by
  fin_cases i <;> simp

/-- Every bilinear form `sabBilin a b i` vanishes at `u₂ = (e₂, [a, b, 1])`. -/
theorem eval_sabBilin_u2 (a b : ℝ) (i : Fin 5) :
    eval (Sum.elim (Pi.single 2 1) ![a, b, 1]) (sabBilin a b i) = 0 := by
  fin_cases i <;> simp; ring

/-- The corrected symmetric `5 × 5` Gram matrix `M` (`\label{EQN Matrix M}`, with `c = a / b`),
fixing the printed `(0, 4)` and `(4, 0)` entries `2 * α 4 * c` to `2 * α 4 * c⁻¹`. -/
noncomputable def sabGramMatrix (a b : ℝ) (α : Fin 5 → ℝ) : Matrix (Fin 5) (Fin 5) ℝ :=
  let c := a / b
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => 12 * α 0 + 2 * α 4 * c⁻¹ ^ 2 | 0, 1 => -(2 * α 4) | 0, 2 => -(2 * α 4 * c⁻¹ ^ 2)
    | 0, 3 => 2 * α 4 | 0, 4 => 2 * α 4 * c⁻¹ | 1, 0 => -(2 * α 4)
    | 1, 1 => 12 * α 1 + 2 * α 4 * c ^ 2 | 1, 2 => 2 * α 4 | 1, 3 => -(2 * α 4 * c ^ 2)
    | 1, 4 => -(2 * α 4 * c) | 2, 0 => -(2 * α 4 * c⁻¹ ^ 2) | 2, 1 => 2 * α 4
    | 2, 2 => 12 * α 2 + 2 * α 4 * c⁻¹ ^ 2 | 2, 3 => -(2 * α 4) | 2, 4 => -(2 * α 4 * c⁻¹)
    | 3, 0 => 2 * α 4 | 3, 1 => -(2 * α 4 * c ^ 2) | 3, 2 => -(2 * α 4)
    | 3, 3 => 12 * α 3 + 2 * α 4 * c ^ 2 | 3, 4 => 2 * α 4 * c | 4, 0 => 2 * α 4 * c⁻¹
    | 4, 1 => -(2 * α 4 * c) | 4, 2 => -(2 * α 4 * c⁻¹) | 4, 3 => 2 * α 4 * c
    | 4, 4 => -(4 * α 4)

/-- Definitional formula for `Papers.arxiv_2404_14440.sabGramMatrix`. -/
theorem sabGramMatrix_def (a b : ℝ) (α : Fin 5 → ℝ) :
    sabGramMatrix a b α =
      let c := a / b
      Matrix.of fun i j ↦ match i, j with
        | 0, 0 => 12 * α 0 + 2 * α 4 * c⁻¹ ^ 2 | 0, 1 => -(2 * α 4) | 0, 2 => -(2 * α 4 * c⁻¹ ^ 2)
        | 0, 3 => 2 * α 4 | 0, 4 => 2 * α 4 * c⁻¹ | 1, 0 => -(2 * α 4)
        | 1, 1 => 12 * α 1 + 2 * α 4 * c ^ 2 | 1, 2 => 2 * α 4 | 1, 3 => -(2 * α 4 * c ^ 2)
        | 1, 4 => -(2 * α 4 * c) | 2, 0 => -(2 * α 4 * c⁻¹ ^ 2) | 2, 1 => 2 * α 4
        | 2, 2 => 12 * α 2 + 2 * α 4 * c⁻¹ ^ 2 | 2, 3 => -(2 * α 4) | 2, 4 => -(2 * α 4 * c⁻¹)
        | 3, 0 => 2 * α 4 | 3, 1 => -(2 * α 4 * c ^ 2) | 3, 2 => -(2 * α 4)
        | 3, 3 => 12 * α 3 + 2 * α 4 * c ^ 2 | 3, 4 => 2 * α 4 * c | 4, 0 => 2 * α 4 * c⁻¹
        | 4, 1 => -(2 * α 4 * c) | 4, 2 => -(2 * α 4 * c⁻¹) | 4, 3 => 2 * α 4 * c
        | 4, 4 => -(4 * α 4) := rfl

/-- `sabGramMatrix a b α` is symmetric. -/
theorem sabGramMatrix_isSymm (a b : ℝ) (α : Fin 5 → ℝ) : (sabGramMatrix a b α).IsSymm := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

private lemma eval_hessianForm_tabBasis (a b : ℝ) (x y : Fin 3 → ℝ) :
    eval (Sum.elim x y) (hessianForm (tabBasis a b 0)) = 12 * (x 0 * y 0) ^ 2 ∧
    eval (Sum.elim x y) (hessianForm (tabBasis a b 1)) = 12 * (x 1 * y 1) ^ 2 ∧
    eval (Sum.elim x y) (hessianForm (tabBasis a b 2)) =
      12 * ((x 0 - a * x 2) * (y 0 - a * y 2)) ^ 2 ∧
    eval (Sum.elim x y) (hessianForm (tabBasis a b 3)) =
      12 * ((x 1 - b * x 2) * (y 1 - b * y 2)) ^ 2 ∧
    eval (Sum.elim x y) (hessianForm (tabBasis a b 4)) =
      2 * x 2 ^ 2 * (b * y 0 - a * y 1) ^ 2 +
        8 * x 2 * (b * x 0 - a * x 1) * y 2 * (b * y 0 - a * y 1) +
        2 * (b * x 0 - a * x 1) ^ 2 * y 2 ^ 2 := by
  have hev4 : ∀ u₀ u₁ u₂ : ℝ,
      eval (Sum.elim x y) (hessianForm ((C u₀ * X 0 + C u₁ * X 1 + C u₂ * X 2) ^ 4)) =
        12 * ((u₀ * x 0 + u₁ * x 1 + u₂ * x 2) * (u₀ * y 0 + u₁ * y 1 + u₂ * y 2)) ^ 2 :=
    fun u₀ u₁ u₂ ↦ by
      rw [eval_hessianForm]
      simp only [eval_pderiv_fourthPower, Fin.sum_univ_three, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val]
      ring
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [show tabBasis a b 0 = (C 1 * X 0 + C 0 * X 1 + C 0 * X 2) ^ 4 by simp, hev4]; ring
  · rw [show tabBasis a b 1 = (C 0 * X 0 + C 1 * X 1 + C 0 * X 2) ^ 4 by simp, hev4]; ring
  · rw [show tabBasis a b 2 = (C 1 * X 0 + C 0 * X 1 + C (-a) * X 2) ^ 4 by
      simp [sub_eq_add_neg], hev4]; ring
  · rw [show tabBasis a b 3 = (C 0 * X 0 + C 1 * X 1 + C (-b) * X 2) ^ 4 by
      simp [sub_eq_add_neg], hev4]; ring
  · rw [eval_hessianForm]; simp only [Fin.sum_univ_three, eval_pderiv2_tabBasis_four]; ring

/-- **Gram Matrix Identity**: for `a ≠ 0` and `b ≠ 0`, the Hessian form of `∑ i, α i • q_i`
equals `sᵀ (sabGramMatrix a b α) s`. -/
theorem hessianForm_linearComb_tabBasis_eq_gram {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0)
    (α : Fin 5 → ℝ) :
    hessianForm (∑ i : Fin 5, α i • tabBasis a b i) =
      ∑ i : Fin 5, ∑ j : Fin 5,
        C (sabGramMatrix a b α i j) * sabBilin a b i * sabBilin a b j := by
  refine MvPolynomial.funext fun z ↦ ?_
  let x : Fin 3 → ℝ := z ∘ Sum.inl
  let y : Fin 3 → ℝ := z ∘ Sum.inr
  have hz : z = Sum.elim x y := by ext k; rcases k with j | j <;> rfl
  rw [hz]
  obtain ⟨h0, h1, h2, h3, h4⟩ := eval_hessianForm_tabBasis a b x y
  rw [hessianForm_sum]
  simp_rw [hessianForm_smul]
  simp only [map_sum, smul_eq_C_mul, map_mul, eval_C, eval_sabBilin_apply]
  simp only [Fin.sum_univ_five, h0, h1, h2, h3, h4, sabGramMatrix, Matrix.of_apply, Fin.isValue,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  field_simp [ha, hb]
  ring

/-- **Matrix $M$ Erratum Counterexample**: the literal printed matrix in `\label{EQN Matrix M}`
(with `2 * α 4 * c` instead of `2 * α 4 * c⁻¹` at `(0, 4)` and `(4, 0)`) fails both
`sᵀ M_printed s = h_p` at `(![1, 0, 1], ![1, 0, 0])` for `a = 2, b = 1, p = q₅` and
`M_printed *ᵥ v = 0` at `α = ![1, 1, 1, 1, -(16 / 34)]`. -/
theorem erratum_matrix_M_counterexample :
    let printedM : ℝ → ℝ → (Fin 5 → ℝ) → Matrix (Fin 5) (Fin 5) ℝ := fun a b α ↦
      let c := a / b
      Matrix.of fun i j : Fin 5 ↦ match i, j with
        | 0, 4 => 2 * α 4 * c
        | 4, 0 => 2 * α 4 * c
        | i, j => sabGramMatrix a b α i j
    let x : Fin 3 → ℝ := ![1, 0, 1]
    let y : Fin 3 → ℝ := ![1, 0, 0]
    let α₁ : Fin 5 → ℝ := ![0, 0, 0, 0, 1]
    let s : Fin 5 → ℝ := fun i ↦ eval (Sum.elim x y) (sabBilin 2 1 i)
    let α₂ : Fin 5 → ℝ := ![1, 1, 1, 1, -(16 / 34)]
    let v : Fin 5 → ℝ :=
      let a : ℝ := 2; let b : ℝ := 1
      let S := b ^ 4 / α₂ 0 + a ^ 4 / α₂ 1 + b ^ 4 / α₂ 2 + a ^ 4 / α₂ 3
      ![2 * a * b ^ 3 / α₂ 0, -(2 * a ^ 3 * b / α₂ 1),
        -(2 * a * b ^ 3 / α₂ 2), 2 * a ^ 3 * b / α₂ 3, S]
    dotProduct s (printedM 2 1 α₁ *ᵥ s) ≠
        eval (Sum.elim x y) (hessianForm (∑ i : Fin 5, α₁ i • tabBasis 2 1 i)) ∧
      IsConeSabCoeff 2 1 α₂ ∧
      printedM 2 1 α₂ *ᵥ v ≠ 0 ∧
      sabGramMatrix 2 1 α₂ *ᵥ v = 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hs : ∀ i : Fin 5, eval (Sum.elim ![1, 0, 1] ![1, 0, 0]) (sabBilin 2 1 i) =
        ![1, 0, -1, 0, 1] i := fun i ↦ by fin_cases i <;> simp; norm_num
    obtain ⟨_, _, _, _, h4⟩ := eval_hessianForm_tabBasis 2 1 ![1, 0, 1] ![1, 0, 0]
    have hsum : (∑ i : Fin 5, (![0, 0, 0, 0, 1] : Fin 5 → ℝ) i • tabBasis 2 1 i) =
        tabBasis 2 1 4 := by simp [Fin.sum_univ_five]
    dsimp only; rw [hsum, h4]
    simp only [hs, dotProduct, Matrix.mulVec, Matrix.of_apply, Fin.sum_univ_five,
      sabGramMatrix, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    norm_num
  · rw [isConeSabCoeff_pos_iff (fun i ↦ by fin_cases i <;> norm_num)]; norm_num
  · intro heq
    have h0 := congrFun heq 0
    simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Fin.sum_univ_five, sabGramMatrix,
      Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.zero_apply] at h0
    norm_num at h0
  · ext i; fin_cases i <;>
      · simp only [Matrix.mulVec, dotProduct, sabGramMatrix, Matrix.of_apply, Fin.sum_univ_five,
          Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.zero_apply]
        norm_num

private lemma isSumSq_smul_sq {σ : Type*} {c : ℝ} (hc : 0 ≤ c) (p : MvPolynomial σ ℝ) :
    IsSumSq (c • p ^ 2) := by
  have hsq : c • p ^ 2 = (C (Real.sqrt c) * p) ^ 2 := by
    rw [smul_eq_C_mul, mul_pow, ← map_pow, Real.sq_sqrt hc]
  rw [hsq]
  exact (IsSquare.sq _).isSumSq

private lemma isSOSConvex_tabBasis_lt_four (a b : ℝ) (i : Fin 4) :
    IsSOSConvex (tabBasis a b i.castSucc) := by
  have hlin : ∀ u₀ u₁ u₂ : ℝ,
      IsSOSConvex ((C u₀ * X 0 + C u₁ * X 1 + C u₂ * X 2 : MvPolynomial (Fin 3) ℝ) ^ 4) :=
    fun u₀ u₁ u₂ ↦ by
      rw [isSOSConvex_iff_isSumSq_hessianForm]
      have heq : hessianForm ((C u₀ * X 0 + C u₁ * X 1 + C u₂ * X 2 :
            MvPolynomial (Fin 3) ℝ) ^ 4) =
          (12 : ℝ) • ((C u₀ * X (Sum.inl 0) + C u₁ * X (Sum.inl 1) + C u₂ * X (Sum.inl 2)) *
            (C u₀ * X (Sum.inr 0) + C u₁ * X (Sum.inr 1) + C u₂ * X (Sum.inr 2))) ^ 2 := by
        refine MvPolynomial.funext fun z ↦ ?_
        let x : Fin 3 → ℝ := z ∘ Sum.inl; let y : Fin 3 → ℝ := z ∘ Sum.inr
        have hz : z = Sum.elim x y := by ext k; rcases k with j | j <;> rfl
        rw [hz, eval_hessianForm]
        simp only [eval_pderiv_fourthPower, Fin.sum_univ_three, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val, smul_eq_C_mul, map_mul, map_pow, map_add, eval_C,
          eval_X, Sum.elim_inl, Sum.elim_inr]
        ring
      rw [heq]; exact isSumSq_smul_sq (by norm_num) _
  fin_cases i <;> dsimp
  · simpa [tabBasis_zero] using hlin 1 0 0
  · simpa [tabBasis_one] using hlin 0 1 0
  · simpa [tabBasis_two, sub_eq_add_neg] using hlin 1 0 (-a)
  · simpa [tabBasis_three, sub_eq_add_neg] using hlin 0 1 (-b)

private lemma hessianForm_tabBasis_sos_identity {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0)
    {α : Fin 5 → ℝ} (hpos : ∀ i : Fin 4, 0 < α i.castSucc) :
    let β : ℝ := -α 4
    let S : ℝ := b ^ 4 / α 0 + a ^ 4 / α 1 + b ^ 4 / α 2 + a ^ 4 / α 3
    let R : ℝ := S / (a ^ 2 * b ^ 2)
    let w : Fin 4 → ℝ := ![-(b / a), a / b, b / a, -(a / b)]
    let t : MvPolynomial (Fin 3 ⊕ Fin 3) ℝ := ∑ i : Fin 4, w i • sabBilin a b i.castSucc
    hessianForm (∑ i : Fin 5, α i • tabBasis a b i) =
      (4 * β) • (sabBilin a b 4 + (1 / 2 : ℝ) • t) ^ 2 +
        (12 - 3 * β * R) • (∑ i : Fin 4, α i.castSucc • sabBilin a b i.castSucc ^ 2) +
        (3 * β) • ∑ i : Fin 4, ∑ j : Fin 4,
          if i < j then
            ((w j * Real.sqrt (α i.castSucc / α j.castSucc)) • sabBilin a b i.castSucc -
              (w i * Real.sqrt (α j.castSucc / α i.castSucc)) • sabBilin a b j.castSucc) ^ 2
          else 0 := by
  intro β S R w t
  rw [hessianForm_linearComb_tabBasis_eq_gram ha hb α]
  refine MvPolynomial.funext fun z ↦ ?_
  let s : Fin 5 → ℝ := fun i ↦ eval z (sabBilin a b i)
  have hsq : ∀ i j : Fin 4,
      Real.sqrt (α i.castSucc / α j.castSucc) ^ 2 = α i.castSucc / α j.castSucc := fun i j ↦
    Real.sq_sqrt (div_nonneg (hpos i).le (hpos j).le)
  have hmul : ∀ i j : Fin 4,
      Real.sqrt (α i.castSucc / α j.castSucc) * Real.sqrt (α j.castSucc / α i.castSucc) = 1 :=
    fun i j ↦ by
      rw [← Real.sqrt_mul (div_nonneg (hpos i).le (hpos j).le),
        div_mul_div_cancel₀ (hpos j).ne', div_self (hpos i).ne', Real.sqrt_one]
  have hif : ∀ i j : Fin 4,
      eval z (if i < j then
          ((w j * Real.sqrt (α i.castSucc / α j.castSucc)) • sabBilin a b i.castSucc -
            (w i * Real.sqrt (α j.castSucc / α i.castSucc)) • sabBilin a b j.castSucc) ^ 2
        else 0) =
        if i < j then
          w j ^ 2 * (α i.castSucc / α j.castSucc) * s i.castSucc ^ 2 -
            2 * w i * w j * s i.castSucc * s j.castSucc +
            w i ^ 2 * (α j.castSucc / α i.castSucc) * s j.castSucc ^ 2
        else 0 := fun i j ↦ by
    split_ifs
    · simp only [map_pow, map_sub, smul_eq_C_mul, map_mul, eval_C]
      have h1 := hsq i j; have h2 := hsq j i; have h3 := hmul i j
      calc (w j * Real.sqrt (α i.castSucc / α j.castSucc) * s i.castSucc -
              w i * Real.sqrt (α j.castSucc / α i.castSucc) * s j.castSucc) ^ 2
          = w j ^ 2 * Real.sqrt (α i.castSucc / α j.castSucc) ^ 2 * s i.castSucc ^ 2 -
            2 * w i * w j * (Real.sqrt (α i.castSucc / α j.castSucc) *
              Real.sqrt (α j.castSucc / α i.castSucc)) * s i.castSucc * s j.castSucc +
            w i ^ 2 * Real.sqrt (α j.castSucc / α i.castSucc) ^ 2 * s j.castSucc ^ 2 := by ring
        _ = _ := by rw [h1, h2, h3]; ring
    · simp
  have h1 : eval z ((4 * β) • (sabBilin a b 4 + (1 / 2 : ℝ) • t) ^ 2) =
      4 * β * (s 4 + 1 / 2 * ∑ i : Fin 4, w i * s i.castSucc) ^ 2 := by simp [t, s, smul_eq_C_mul]
  have h2 : eval z ((12 - 3 * β * R) • ∑ i : Fin 4, α i.castSucc • sabBilin a b i.castSucc ^ 2) =
      (12 - 3 * β * R) * ∑ i : Fin 4, α i.castSucc * s i.castSucc ^ 2 := by simp [s, smul_eq_C_mul]
  have h3 : eval z ((3 * β) • ∑ i : Fin 4, ∑ j : Fin 4, if i < j then
        ((w j * Real.sqrt (α i.castSucc / α j.castSucc)) • sabBilin a b i.castSucc -
          (w i * Real.sqrt (α j.castSucc / α i.castSucc)) • sabBilin a b j.castSucc) ^ 2
        else 0) = 3 * β * ∑ i : Fin 4, ∑ j : Fin 4, if i < j then
          w j ^ 2 * (α i.castSucc / α j.castSucc) * s i.castSucc ^ 2 -
            2 * w i * w j * s i.castSucc * s j.castSucc +
            w i ^ 2 * (α j.castSucc / α i.castSucc) * s j.castSucc ^ 2 else 0 := by
    rw [smul_eq_C_mul, map_mul, eval_C, map_sum]
    exact congrArg _ (Finset.sum_congr rfl fun i _ ↦ by
      rw [map_sum]; exact Finset.sum_congr rfl fun j _ ↦ hif i j)
  rw [map_sum, map_add, map_add, h1, h2, h3]
  simp only [map_sum, map_mul, eval_C, s]
  change ∑ i : Fin 5, ∑ j : Fin 5, sabGramMatrix a b α i j * s i * s j =
    4 * β * (s 4 + 1 / 2 * ∑ i : Fin 4, w i * s i.castSucc) ^ 2 +
      (12 - 3 * β * R) * ∑ i : Fin 4, α i.castSucc * s i.castSucc ^ 2 +
      3 * β * ∑ i : Fin 4, ∑ j : Fin 4, if i < j then
        w j ^ 2 * (α i.castSucc / α j.castSucc) * s i.castSucc ^ 2 -
          2 * w i * w j * s i.castSucc * s j.castSucc +
          w i ^ 2 * (α j.castSucc / α i.castSucc) * s j.castSucc ^ 2 else 0
  have h0pos : 0 < α 0 := hpos 0; have h1pos : 0 < α 1 := hpos 1
  have h2pos : 0 < α 2 := hpos 2; have h3pos : 0 < α 3 := hpos 3
  simp only [Fin.sum_univ_five, Fin.sum_univ_four, sabGramMatrix, Matrix.of_apply, Fin.isValue,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, β, S, R, w]
  norm_num; field_simp [ha, hb, h0pos.ne', h1pos.ne', h2pos.ne', h3pos.ne']; ring

private lemma isSumSq_finset_sum {κ : Type*} {s : Finset κ}
    {f : κ → MvPolynomial (Fin 3 ⊕ Fin 3) ℝ} (hf : ∀ i ∈ s, IsSumSq (f i)) :
    IsSumSq (∑ i ∈ s, f i) :=
  Finset.sum_induction f IsSumSq (fun _ _ ↦ IsSumSq.add) IsSumSq.zero hf

/-- Any linear combination `∑ i, α i • tabBasis a b i` satisfying `IsConeSabCoeff a b α` is
SOS-convex. -/
theorem isSOSConvex_linearComb_tabBasis_of_isConeSabCoeff {a b : ℝ} {α : Fin 5 → ℝ}
    (hα : IsConeSabCoeff a b α) : IsSOSConvex (∑ i : Fin 5, α i • tabBasis a b i) := by
  classical
  rw [isConeSabCoeff_iff] at hα
  obtain ⟨hnn, h4, hz, hbd⟩ := hα
  have hsum4 : ∀ c : Fin 5 → ℝ, (∀ i : Fin 4, 0 ≤ c i.castSucc) → c 4 = 0 →
      IsSOSConvex (∑ i : Fin 5, c i • tabBasis a b i) := fun c hcnn hc4 ↦ by
    rw [Fin.sum_univ_five, hc4, zero_smul, add_zero]
    exact ((((isSOSConvex_tabBasis_lt_four a b 0).smul (hcnn 0)).add
      ((isSOSConvex_tabBasis_lt_four a b 1).smul (hcnn 1))).add
      ((isSOSConvex_tabBasis_lt_four a b 2).smul (hcnn 2))).add
      ((isSOSConvex_tabBasis_lt_four a b 3).smul (hcnn 3))
  by_cases hex : ∃ i : Fin 4, α i.castSucc = 0
  · obtain ⟨i, hi⟩ := hex; exact hsum4 α hnn (hz i hi)
  · have hpos : ∀ i : Fin 4, 0 < α i.castSucc := fun i ↦
      lt_of_le_of_ne (hnn i) (fun heq ↦ hex ⟨i, heq.symm⟩)
    by_cases hab : a = 0 ∨ b = 0
    · have h4zero : α 4 • tabBasis a b 4 = 0 := by
        by_cases hboth : a = 0 ∧ b = 0
        · rw [hboth.1, hboth.2]; simp
        · have hSpos : 0 < b ^ 4 / α 0 + a ^ 4 / α 1 + b ^ 4 / α 2 + a ^ 4 / α 3 := by
            rcases hab with rfl | rfl
            · have hb : b ≠ 0 := fun h ↦ hboth ⟨rfl, h⟩
              have h0 : 0 < b ^ 4 / α 0 := div_pos (by positivity) (hpos 0)
              have h2 : 0 ≤ b ^ 4 / α 2 := div_nonneg (by positivity) (hpos 2).le
              linarith [show (0 : ℝ) ^ 4 / α 1 = 0 by simp, show (0 : ℝ) ^ 4 / α 3 = 0 by simp]
            · have ha : a ≠ 0 := fun h ↦ hboth ⟨h, rfl⟩
              have h1 : 0 < a ^ 4 / α 1 := div_pos (by positivity) (hpos 1)
              have h3 : 0 ≤ a ^ 4 / α 3 := div_nonneg (by positivity) (hpos 3).le
              linarith [show (0 : ℝ) ^ 4 / α 0 = 0 by simp, show (0 : ℝ) ^ 4 / α 2 = 0 by simp]
          have hle0 := hbd hpos
          have hab0 : -(4 * a ^ 2 * b ^ 2) = 0 := by rcases hab with rfl | rfl <;> ring
          rw [hab0] at hle0
          have hge0 := mul_nonpos_of_nonpos_of_nonneg h4 hSpos.le
          have hα4 : α 4 = 0 := (mul_eq_zero.mp (by linarith :
            α 4 * (b ^ 4 / α 0 + a ^ 4 / α 1 + b ^ 4 / α 2 + a ^ 4 / α 3) = 0)).resolve_right
            hSpos.ne'
          rw [hα4, zero_smul]
      have hsum_eq : ∑ i : Fin 5, α i • tabBasis a b i =
          ∑ i : Fin 5, (Function.update α 4 0 i) • tabBasis a b i := by
        rw [Fin.sum_univ_five, Fin.sum_univ_five, h4zero, add_zero]; simp
      rw [hsum_eq]
      exact hsum4 _ (fun i ↦ by
        rw [Function.update_of_ne (show i.castSucc ≠ 4 from (Fin.castSucc_lt_last i).ne)]
        exact hnn i) (by simp)
    · push Not at hab
      obtain ⟨ha, hb⟩ := hab
      rw [isSOSConvex_iff_isSumSq_hessianForm, hessianForm_tabBasis_sos_identity ha hb hpos]
      set β : ℝ := -α 4
      set S : ℝ := b ^ 4 / α 0 + a ^ 4 / α 1 + b ^ 4 / α 2 + a ^ 4 / α 3
      set R : ℝ := S / (a ^ 2 * b ^ 2)
      have hβ : 0 ≤ β := neg_nonneg.mpr h4
      have hab2 : 0 < a ^ 2 * b ^ 2 := mul_pos (sq_pos_of_ne_zero ha) (sq_pos_of_ne_zero hb)
      have hR : β * R ≤ 4 := by
        dsimp [R]; rw [← mul_div_assoc, div_le_iff₀ hab2]; linarith [hbd hpos]
      refine ((isSumSq_smul_sq (by linarith) _).add ?_).add ?_
      · rw [Finset.smul_sum]
        refine isSumSq_finset_sum fun i _ ↦ ?_
        rw [smul_smul]; exact isSumSq_smul_sq (mul_nonneg (by linarith) (hpos i).le) _
      · rw [Finset.smul_sum]
        refine isSumSq_finset_sum fun i _ ↦ ?_
        rw [Finset.smul_sum]
        refine isSumSq_finset_sum fun j _ ↦ ?_
        split_ifs
        · exact isSumSq_smul_sq (by linarith) _
        · simp [IsSumSq.zero]

/-- **Lemma `lem:Sa,b.sos-convex`**: every ternary quartic form in `coneSab a b` is SOS-convex. -/
theorem isSOSConvex_of_mem_coneSab {a b : ℝ}
    {p : MvPolynomial.homogeneousSubmodule (Fin 3) ℝ 4} (hp : p ∈ coneSab a b) :
    IsSOSConvex p.1 := by
  obtain ⟨α, hα, rfl⟩ := hp
  simpa only [Submodule.coe_sum, Submodule.coe_smul_of_tower, coe_tabBasisSub] using
    isSOSConvex_linearComb_tabBasis_of_isConeSabCoeff hα

end GramAndSOSConvexity

/-! ### Section 3: Repaired Nontrivial Zero Lemma and Erratum 4 Counterexamples -/

section NontrivialZero

private lemma eval_sabBilin_relation (a b : ℝ) (x y : Fin 3 → ℝ) :
    let s : Fin 5 → ℝ := fun i ↦ eval (Sum.elim x y) (sabBilin a b i)
    a * b * y 2 * (a * x 1 - b * x 0) =
      a * b * s 4 + b ^ 2 * (s 2 - s 0) - a ^ 2 * (s 3 - s 1) := by
  simp only [eval_sabBilin_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring

private lemma exists_eval_sabBilin_eq_nullVec {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0)
    {α : Fin 4 → ℝ} (hpos : ∀ i : Fin 4, 0 < α i)
    (hD_alt : b ^ 4 / α 0 + a ^ 4 / α 1 ≠ b ^ 4 / α 2 + a ^ 4 / α 3)
    (hD_bal : b ^ 4 / α 0 + b ^ 4 / α 2 ≠ a ^ 4 / α 1 + a ^ 4 / α 3) :
    ∃ x y : Fin 3 → ℝ,
      x 0 ≠ 0 ∧ x 1 ≠ 0 ∧ y 0 ≠ 0 ∧ y 1 ≠ 0 ∧
      let S := b ^ 4 / α 0 + a ^ 4 / α 1 + b ^ 4 / α 2 + a ^ 4 / α 3
      let v : Fin 5 → ℝ :=
        ![2 * a * b ^ 3 / α 0, -(2 * a ^ 3 * b / α 1),
          -(2 * a * b ^ 3 / α 2), 2 * a ^ 3 * b / α 3, S]
      ∀ i : Fin 5, eval (Sum.elim x y) (sabBilin a b i) = v i := by
  let S : ℝ := b ^ 4 / α 0 + a ^ 4 / α 1 + b ^ 4 / α 2 + a ^ 4 / α 3
  let v₀ : ℝ := 2 * a * b ^ 3 / α 0
  let v₁ : ℝ := -(2 * a ^ 3 * b / α 1)
  let v₂ : ℝ := -(2 * a * b ^ 3 / α 2)
  let v₃ : ℝ := 2 * a ^ 3 * b / α 3
  let v₄ : ℝ := S
  have h0pos : 0 < α 0 := hpos 0; have h1pos : 0 < α 1 := hpos 1
  have h2pos : 0 < α 2 := hpos 2; have h3pos : 0 < α 3 := hpos 3
  have ha0 : α 0 ≠ 0 := h0pos.ne'; have ha1 : α 1 ≠ 0 := h1pos.ne'
  have ha2 : α 2 ≠ 0 := h2pos.ne'; have ha3 : α 3 ≠ 0 := h3pos.ne'
  have hv₀ : v₀ ≠ 0 := div_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero ha) (pow_ne_zero 3 hb)) ha0
  have hv₁ : v₁ ≠ 0 := neg_ne_zero.mpr
    (div_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero (pow_ne_zero 3 ha)) hb) ha1)
  have hSpos : 0 < S := by positivity
  let D₁ : ℝ := b ^ 4 / α 0 + b ^ 4 / α 2 - a ^ 4 / α 1 - a ^ 4 / α 3
  let D₂ : ℝ := b ^ 4 / α 0 + a ^ 4 / α 1 - b ^ 4 / α 2 - a ^ 4 / α 3
  have hD1 : D₁ ≠ 0 := fun h ↦ hD_bal (by linarith)
  have hD2 : D₂ ≠ 0 := fun h ↦ hD_alt (by linarith)
  have hroot_gen : ∀ A B C sgn : ℝ, A ≠ 0 → sgn ^ 2 = B ^ 2 - 4 * A * C →
      A * ((-B + sgn) / (2 * A)) ^ 2 + B * ((-B + sgn) / (2 * A)) + C = 0 :=
    fun A B C sgn hA hsgn ↦ by
      have h2A : 2 * A ≠ 0 := mul_ne_zero two_ne_zero hA
      field_simp; linear_combination hsgn
  let c₀ : ℝ := (b * v₀ - a * v₄) * (a * v₀) - v₂ * (b * v₀) * a
  let c₁ : ℝ := (b * v₀ - a * v₄) * (a * v₄ - b * v₀) + (-a * v₁) * (a * v₀) -
    v₂ * (b * v₀ * (-b) + (-a * v₁) * a)
  let c₂ : ℝ := (-a * v₁) * (a * v₄ - b * v₀) - v₂ * (-a * v₁) * (-b)
  have hP : ∀ t : ℝ, c₂ * t ^ 2 + c₁ * t + c₀ =
      (b * v₀ - a * v₁ * t - a * v₄) * (v₀ * (a - b * t) + a * v₄ * t) -
        v₂ * (b * v₀ - a * v₁ * t) * (a - b * t) := fun t ↦ by dsimp [c₀, c₁, c₂]; ring
  have hc₀ : c₀ = a ^ 2 * v₀ * D₁ := by dsimp [c₀, v₀, v₂, v₄, S, D₁]; field_simp; ring
  have hc₂ : c₂ = a ^ 2 * v₁ * D₁ := by dsimp [c₂, v₀, v₁, v₂, v₄, S, D₁]; field_simp; ring
  have hprod : c₀ * c₂ < 0 := by
    rw [hc₀, hc₂, show (a ^ 2 * v₀ * D₁) * (a ^ 2 * v₁ * D₁) =
      -(4 * a ^ 8 * b ^ 4 / (α 0 * α 1)) * D₁ ^ 2 by dsimp [v₀, v₁]; field_simp; ring]
    have hD1sq : 0 < D₁ ^ 2 := sq_pos_of_ne_zero hD1
    have hpos_num : 0 < 4 * a ^ 8 * b ^ 4 / (α 0 * α 1) * D₁ ^ 2 := by positivity
    linarith
  have hc2ne : c₂ ≠ 0 := fun h ↦ by simp [h] at hprod
  let disc : ℝ := c₁ ^ 2 - 4 * c₂ * c₀
  have hdisc : 0 < disc := by
    have : 0 < -(4 * (c₀ * c₂)) := by linarith
    dsimp [disc]; nlinarith [sq_nonneg c₁]
  let r₁ : ℝ := (-c₁ + Real.sqrt disc) / (2 * c₂)
  let r₂ : ℝ := (-c₁ - Real.sqrt disc) / (2 * c₂)
  have hr1 : c₂ * r₁ ^ 2 + c₁ * r₁ + c₀ = 0 :=
    hroot_gen c₂ c₁ c₀ (Real.sqrt disc) hc2ne (Real.sq_sqrt hdisc.le)
  have hr2 : c₂ * r₂ ^ 2 + c₁ * r₂ + c₀ = 0 := by
    simpa [r₂, sub_eq_add_neg] using
      hroot_gen c₂ c₁ c₀ (-Real.sqrt disc) hc2ne (by rw [neg_sq, Real.sq_sqrt hdisc.le])
  have hrprod : r₁ * r₂ < 0 := by
    have heq : r₁ * r₂ = (c₀ * c₂) / c₂ ^ 2 := by
      dsimp [r₁, r₂]; have hsq : Real.sqrt disc ^ 2 = disc := Real.sq_sqrt hdisc.le
      field_simp; linear_combination -hsq
    rw [heq]; exact div_neg_of_neg_of_pos hprod (sq_pos_of_ne_zero hc2ne)
  obtain ⟨t, htpos, htroot⟩ : ∃ t : ℝ, 0 < t ∧ c₂ * t ^ 2 + c₁ * t + c₀ = 0 := by
    by_cases h1 : 0 < r₁; · exact ⟨r₁, h1, hr1⟩
    · exact ⟨r₂, lt_of_not_ge fun h2 ↦
        hrprod.not_ge (mul_nonneg_of_nonpos_of_nonpos (not_lt.mp h1) h2), hr2⟩
  rw [hP] at htroot
  have hden1 : a - b * t ≠ 0 := fun h ↦ by
    rw [show t = a / b from eq_div_of_mul_eq hb (by linarith)] at htroot
    rw [show (b * v₀ - a * v₁ * (a / b) - a * v₄) * (v₀ * (a - b * (a / b)) + a * v₄ * (a / b)) -
        v₂ * (b * v₀ - a * v₁ * (a / b)) * (a - b * (a / b)) = (a ^ 3 / b) * S * D₂ by
      dsimp [v₀, v₁, v₂, v₄, S, D₂]; field_simp; ring] at htroot
    exact mul_ne_zero (mul_ne_zero (div_ne_zero (pow_ne_zero 3 ha) hb) hSpos.ne') hD2 htroot
  have hden2 : b * v₀ - a * v₁ * t ≠ 0 := fun h ↦ by
    rw [show t = (b * v₀) / (a * v₁) from eq_div_of_mul_eq (mul_ne_zero ha hv₁) (by linarith)]
      at htroot
    rw [show (b * v₀ - a * v₁ * (b * v₀ / (a * v₁)) - a * v₄) *
          (v₀ * (a - b * (b * v₀ / (a * v₁))) + a * v₄ * (b * v₀ / (a * v₁))) -
        v₂ * (b * v₀ - a * v₁ * (b * v₀ / (a * v₁))) * (a - b * (b * v₀ / (a * v₁))) =
        a * b * S * (v₀ / v₁) * D₂ by
      dsimp [v₀, v₁, v₂, v₄, S, D₂]; field_simp; ring] at htroot
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ha hb) hSpos.ne')
      (div_ne_zero hv₀ hv₁)) hD2 htroot
  have hden2' : b * (v₀ / t) - a * v₁ ≠ 0 := by
    rw [show b * (v₀ / t) - a * v₁ = (b * v₀ - a * v₁ * t) / t by field_simp [htpos.ne']]
    exact div_ne_zero hden2 htpos.ne'
  let x : Fin 3 → ℝ := ![t, 1, v₄ / (b * (v₀ / t) - a * v₁)]
  let y : Fin 3 → ℝ := ![v₀ / t, v₁, -v₄ / (a - b * t)]
  have hx0 : x 0 = t := rfl; have hx1 : x 1 = 1 := rfl
  have hx2 : x 2 = v₄ / (b * (v₀ / t) - a * v₁) := rfl
  have hy0 : y 0 = v₀ / t := rfl; have hy1 : y 1 = v₁ := rfl
  have hy2 : y 2 = -v₄ / (a - b * t) := rfl
  refine ⟨x, y, htpos.ne', one_ne_zero, div_ne_zero hv₀ htpos.ne', hv₁, fun i ↦ ?_⟩
  have hs0 : eval (Sum.elim x y) (sabBilin a b 0) = v₀ := by
    rw [eval_sabBilin_apply]; dsimp; rw [hx0, hy0]; exact mul_div_cancel₀ _ htpos.ne'
  have hs1 : eval (Sum.elim x y) (sabBilin a b 1) = v₁ := by
    rw [eval_sabBilin_apply]; dsimp; rw [hx1, hy1, one_mul]
  have hs4 : eval (Sum.elim x y) (sabBilin a b 4) = v₄ := by
    rw [eval_sabBilin_apply]; dsimp; rw [hx2, hy0, hy1]; exact div_mul_cancel₀ _ hden2'
  have hs2 : eval (Sum.elim x y) (sabBilin a b 2) = v₂ := by
    rw [eval_sabBilin_apply]; dsimp; rw [hx0, hx2, hy0, hy2]
    have hD : (t - a * (v₄ / (b * (v₀ / t) - a * v₁))) * (b * (v₀ / t) - a * v₁) =
        t * (b * (v₀ / t) - a * v₁) - a * v₄ := by rw [sub_mul, mul_assoc, div_mul_cancel₀ _ hden2']
    have hA : (t - a * (v₄ / (b * (v₀ / t) - a * v₁))) * (b * v₀ - a * v₁ * t) =
        t * (b * v₀ - a * v₁ * t - a * v₄) := by
      have hmul : b * v₀ - a * v₁ * t = t * (b * (v₀ / t) - a * v₁) := by field_simp [htpos.ne']
      calc _ = t * ((t - a * (v₄ / (b * (v₀ / t) - a * v₁))) * (b * (v₀ / t) - a * v₁)) := by
            rw [hmul]; ring
        _ = t * (t * (b * (v₀ / t) - a * v₁) - a * v₄) := by rw [hD]
        _ = _ := by rw [← hmul]
    have hB : (v₀ / t - a * (-v₄ / (a - b * t))) * (t * (a - b * t)) =
        v₀ * (a - b * t) + a * v₄ * t := by
      calc _ = (v₀ / t * t) * (a - b * t) - a * t * ((-v₄ / (a - b * t)) * (a - b * t)) := by ring
        _ = _ := by rw [div_mul_cancel₀ _ htpos.ne', div_mul_cancel₀ _ hden1]; ring
    have hprod_eq : ((t - a * (v₄ / (b * (v₀ / t) - a * v₁))) *
          (v₀ / t - a * (-v₄ / (a - b * t))) - v₂) * ((b * v₀ - a * v₁ * t) * (a - b * t)) =
        (b * v₀ - a * v₁ * t - a * v₄) * (v₀ * (a - b * t) + a * v₄ * t) -
          v₂ * (b * v₀ - a * v₁ * t) * (a - b * t) := by
      calc _ = ((t - a * (v₄ / (b * (v₀ / t) - a * v₁))) * (b * v₀ - a * v₁ * t)) *
              ((v₀ / t - a * (-v₄ / (a - b * t))) * (t * (a - b * t))) * t⁻¹ -
            v₂ * (b * v₀ - a * v₁ * t) * (a - b * t) := by field_simp [htpos.ne']
        _ = (t * (b * v₀ - a * v₁ * t - a * v₄)) * (v₀ * (a - b * t) + a * v₄ * t) * t⁻¹ -
            v₂ * (b * v₀ - a * v₁ * t) * (a - b * t) := by rw [hA, hB]
        _ = _ := by field_simp [htpos.ne']
    rw [htroot] at hprod_eq
    exact sub_eq_zero.mp ((mul_eq_zero.mp hprod_eq).resolve_right (mul_ne_zero hden2 hden1))
  have hs3 : eval (Sum.elim x y) (sabBilin a b 3) = v₃ := by
    have hrel := eval_sabBilin_relation a b x y
    have hxy : a * b * y 2 * (a * x 1 - b * x 0) = -(a * b * v₄) := by
      rw [hx0, hx1, hy2]; field_simp [hden1]
    have hvrel : -(a * b * v₄) = a * b * v₄ + b ^ 2 * (v₂ - v₀) - a ^ 2 * (v₃ - v₁) := by
      dsimp [v₀, v₁, v₂, v₃, v₄, S]; field_simp; ring
    have hsub : a ^ 2 * (eval (Sum.elim x y) (sabBilin a b 3) - v₃) = 0 := by
      linear_combination hrel - hxy - hvrel + a * b * hs4 + b ^ 2 * (hs2 - hs0) + a ^ 2 * hs1
    exact sub_eq_zero.mp ((mul_eq_zero.mp hsub).resolve_left (pow_ne_zero 2 ha))
  fin_cases i <;> assumption

private lemma sabGramMatrix_mulVec_nullVec {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0)
    {α : Fin 5 → ℝ} (hpos : ∀ i : Fin 4, 0 < α i.castSucc) :
    let S : ℝ := b ^ 4 / α 0 + a ^ 4 / α 1 + b ^ 4 / α 2 + a ^ 4 / α 3
    let v : Fin 5 → ℝ :=
      ![2 * a * b ^ 3 / α 0, -(2 * a ^ 3 * b / α 1),
        -(2 * a * b ^ 3 / α 2), 2 * a ^ 3 * b / α 3, S]
    dotProduct v (sabGramMatrix a b α *ᵥ v) = 12 * S * (4 * a ^ 2 * b ^ 2 + α 4 * S) := by
  intro S v
  have ha0 : α 0 ≠ 0 := (hpos 0).ne'; have ha1 : α 1 ≠ 0 := (hpos 1).ne'
  have ha2 : α 2 ≠ 0 := (hpos 2).ne'; have ha3 : α 3 ≠ 0 := (hpos 3).ne'
  simp only [dotProduct, Matrix.mulVec, sabGramMatrix, Matrix.of_apply, Fin.sum_univ_five,
    Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, v, S]
  field_simp [ha, hb, ha0, ha1, ha2, ha3]
  ring

private lemma eval_gram_eq_dotProduct_mulVec (a b : ℝ) (α : Fin 5 → ℝ) (x y : Fin 3 → ℝ)
    (v : Fin 5 → ℝ) (hs : ∀ i : Fin 5, eval (Sum.elim x y) (sabBilin a b i) = v i) :
    eval (Sum.elim x y) (∑ i : Fin 5, ∑ j : Fin 5,
        C (sabGramMatrix a b α i j) * sabBilin a b i * sabBilin a b j) =
      dotProduct v (sabGramMatrix a b α *ᵥ v) := by
  have hsymm := sabGramMatrix_isSymm a b α
  simp only [map_sum, map_mul, eval_C, dotProduct, Matrix.mulVec, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
    rw [hs i, hs j, show sabGramMatrix a b α j i = sabGramMatrix a b α i j from
      congrFun (congrFun hsymm i) j]
    ring

/-- **Repaired Lemma `LEMMA Nontrivial Zero`**: if `a ≠ 0`, `b ≠ 0`, `α₀, ..., α₃ > 0`, `α₄` attains
its lower boundary `-4a²b² / (b⁴/α₀ + a⁴/α₁ + b⁴/α₂ + a⁴/α₃)`, AND the two sharp non-degeneracy
conditions `b⁴/α₀ + a⁴/α₁ ≠ b⁴/α₂ + a⁴/α₃` and `b⁴/α₀ + b⁴/α₂ ≠ a⁴/α₁ + a⁴/α₃` hold, then
`hessianForm (∑ i, α i • tabBasis a b i)` has a nontrivial zero with `x₀, x₁, y₀, y₁ ≠ 0`. -/
theorem exists_nontrivial_zero_hessianForm {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0)
    {α : Fin 5 → ℝ} (hpos : ∀ i : Fin 4, 0 < α i.castSucc)
    (h4 : α 4 = -(4 * a ^ 2 * b ^ 2) /
      (b ^ 4 / α 0 + a ^ 4 / α 1 + b ^ 4 / α 2 + a ^ 4 / α 3))
    (hD_alt : b ^ 4 / α 0 + a ^ 4 / α 1 ≠ b ^ 4 / α 2 + a ^ 4 / α 3)
    (hD_bal : b ^ 4 / α 0 + b ^ 4 / α 2 ≠ a ^ 4 / α 1 + a ^ 4 / α 3) :
    ∃ x y : Fin 3 → ℝ,
      x 0 ≠ 0 ∧ x 1 ≠ 0 ∧ y 0 ≠ 0 ∧ y 1 ≠ 0 ∧
      eval (Sum.elim x y) (hessianForm (∑ i : Fin 5, α i • tabBasis a b i)) = 0 := by
  obtain ⟨x, y, hx0, hx1, hy0, hy1, hs⟩ :=
    exists_eval_sabBilin_eq_nullVec ha hb (α := fun i ↦ α i.castSucc) hpos hD_alt hD_bal
  refine ⟨x, y, hx0, hx1, hy0, hy1, ?_⟩
  rw [hessianForm_linearComb_tabBasis_eq_gram ha hb α]
  let S : ℝ := b ^ 4 / α 0 + a ^ 4 / α 1 + b ^ 4 / α 2 + a ^ 4 / α 3
  let v : Fin 5 → ℝ :=
    ![2 * a * b ^ 3 / α 0, -(2 * a ^ 3 * b / α 1),
      -(2 * a * b ^ 3 / α 2), 2 * a ^ 3 * b / α 3, S]
  have hs' : ∀ i : Fin 5, eval (Sum.elim x y) (sabBilin a b i) = v i := fun i ↦ by
    simpa [S, v] using hs i
  have h0pos : 0 < α 0 := hpos 0; have h1pos : 0 < α 1 := hpos 1
  have h2pos : 0 < α 2 := hpos 2; have h3pos : 0 < α 3 := hpos 3
  have hSpos : 0 < S := by positivity
  rw [eval_gram_eq_dotProduct_mulVec a b α x y v hs', sabGramMatrix_mulVec_nullVec ha hb hpos,
    show 4 * a ^ 2 * b ^ 2 + α 4 * S = 0 by rw [h4, div_mul_cancel₀ _ hSpos.ne']; ring, mul_zero]

private lemma sab_counterexample_zero_elim {α : Fin 5 → ℝ} (hpos : ∀ i : Fin 4, 0 < α i.castSucc)
    (h4 : α 4 = -4 / (1 / α 0 + 1 / α 1 + 1 / α 2 + 1 / α 3))
    {x y : Fin 3 → ℝ}
    (hz : eval (Sum.elim x y) (hessianForm (∑ i : Fin 5, α i • tabBasis 1 1 i)) = 0) :
    let s₀ := x 0 * y 0
    x 1 * y 1 = -(α 0 / α 1) * s₀ ∧
      (x 0 - x 2) * (y 0 - y 2) = -(α 0 / α 2) * s₀ ∧
      (x 1 - x 2) * (y 1 - y 2) = (α 0 / α 3) * s₀ ∧
      x 2 * (y 0 - y 1) = (1 / 2 : ℝ) *
        (s₀ + (α 0 / α 1) * s₀ + (α 0 / α 2) * s₀ + (α 0 / α 3) * s₀) ∧
      y 2 * (x 1 - x 0) = -(1 / 2 : ℝ) *
        (s₀ + (α 0 / α 1) * s₀ + (α 0 / α 2) * s₀ + (α 0 / α 3) * s₀) := by
  have h0pos : 0 < α 0 := hpos 0; have h1pos : 0 < α 1 := hpos 1
  have h2pos : 0 < α 2 := hpos 2; have h3pos : 0 < α 3 := hpos 3
  let S : ℝ := 1 ^ 4 / α 0 + 1 ^ 4 / α 1 + 1 ^ 4 / α 2 + 1 ^ 4 / α 3
  have hSpos : 0 < S := by positivity
  have hid := congrArg (eval (Sum.elim x y))
    (hessianForm_tabBasis_sos_identity (a := 1) (b := 1) one_ne_zero one_ne_zero hpos)
  have hR_eq : 12 - 3 * (-α 4) * (S / (1 ^ 2 * 1 ^ 2)) = 0 := by
    have hS' : 1 / α 0 + 1 / α 1 + 1 / α 2 + 1 / α 3 = S := by simp [S]
    rw [h4, hS']; field_simp [hSpos.ne']; ring
  have hβpos : 0 < -α 4 := by
    rw [h4]; have hS' : 0 < 1 / α 0 + 1 / α 1 + 1 / α 2 + 1 / α 3 := by positivity
    linarith [div_neg_of_neg_of_pos (by norm_num : (-4 : ℝ) < 0) hS']
  set s : Fin 5 → ℝ := fun i ↦ eval (Sum.elim x y) (sabBilin 1 1 i)
  set w : Fin 4 → ℝ := ![-(1 / 1), 1 / 1, 1 / 1, -(1 / 1)]
  have hw : w = ![-1, 1, 1, -1] := by ext i; fin_cases i <;> norm_num [w]
  let term : Fin 4 → Fin 4 → MvPolynomial (Fin 3 ⊕ Fin 3) ℝ := fun i j ↦
    if i < j then
      ((w j * Real.sqrt (α i.castSucc / α j.castSucc)) • sabBilin 1 1 i.castSucc -
        (w i * Real.sqrt (α j.castSucc / α i.castSucc)) • sabBilin 1 1 j.castSucc) ^ 2
    else 0
  have h1_eval : eval (Sum.elim x y) ((4 * -α 4) • (sabBilin 1 1 4 + (1 / 2 : ℝ) •
      ∑ i : Fin 4, w i • sabBilin 1 1 i.castSucc) ^ 2) =
      4 * -α 4 * (s 4 + 1 / 2 * ∑ i : Fin 4, w i * s i.castSucc) ^ 2 := by
    simp [s, smul_eq_C_mul]
  have h3_eval : eval (Sum.elim x y) ((3 * -α 4) • ∑ i : Fin 4, ∑ j : Fin 4, term i j) =
      3 * -α 4 * ∑ i : Fin 4, ∑ j : Fin 4, eval (Sum.elim x y) (term i j) := by
    rw [smul_eq_C_mul, map_mul, eval_C, map_sum]; simp_rw [map_sum]
  rw [hz, hR_eq, zero_smul, add_zero, map_add, h1_eval, h3_eval] at hid
  have hterm_nn : ∀ i j : Fin 4, 0 ≤ eval (Sum.elim x y) (term i j) := fun i j ↦ by
    dsimp [term]; split_ifs <;> simp [sq_nonneg]
  have hsum_nonneg : 0 ≤ 3 * -α 4 * ∑ i : Fin 4, ∑ j : Fin 4, eval (Sum.elim x y) (term i j) :=
    mul_nonneg (by linarith) (Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ hterm_nn i j)
  have h1_nn : 0 ≤ 4 * -α 4 * (s 4 + 1 / 2 * ∑ i : Fin 4, w i * s i.castSucc) ^ 2 :=
    mul_nonneg (by linarith) (sq_nonneg _)
  have hterm0 : 4 * -α 4 * (s 4 + 1 / 2 * ∑ i : Fin 4, w i * s i.castSucc) ^ 2 = 0 := by linarith
  have hs4 : s 4 = -(1 / 2 : ℝ) * ∑ i : Fin 4, ![-1, 1, 1, -1] i * s i.castSucc := by
    have hsq0 := sq_eq_zero_iff.mp ((mul_eq_zero.mp hterm0).resolve_left (by linarith))
    rw [← hw]; linarith
  have hsum_sq : ∑ i : Fin 4, ∑ k : Fin 4, eval (Sum.elim x y) (term i k) = 0 :=
    (mul_eq_zero.mp (by linarith : 3 * -α 4 * _ = 0)).resolve_left (by linarith)
  have hratio : ∀ j : Fin 4, j ≠ 0 →
      s j.castSucc = (w j / w 0) * (α 0 / α j.castSucc) * s 0 := fun j hj ↦ by
    have hposj : (0 : Fin 4) < j := Fin.pos_iff_ne_zero.mpr hj
    have hij := (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦ hterm_nn 0 k).mp
      ((Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦
        Finset.sum_nonneg fun k _ ↦ hterm_nn i k).mp hsum_sq 0 (Finset.mem_univ 0))
      j (Finset.mem_univ j)
    dsimp [term] at hij; simp only [hposj, ↓reduceIte] at hij
    have hlin : w j * Real.sqrt (α 0 / α j.castSucc) * s 0 -
        w 0 * Real.sqrt (α j.castSucc / α 0) * s j.castSucc = 0 :=
      sq_eq_zero_iff.mp (by simpa [s, smul_eq_C_mul] using hij)
    have hsqrt1 : Real.sqrt (α 0 / α j.castSucc) * Real.sqrt (α 0 * α j.castSucc) = α 0 := by
      rw [← Real.sqrt_mul (div_nonneg h0pos.le (hpos j).le),
        show α 0 / α j.castSucc * (α 0 * α j.castSucc) = α 0 ^ 2 by
          field_simp [(hpos j).ne'], Real.sqrt_sq h0pos.le]
    have hsqrt2 : Real.sqrt (α j.castSucc / α 0) * Real.sqrt (α 0 * α j.castSucc) =
        α j.castSucc := by
      rw [← Real.sqrt_mul (div_nonneg (hpos j).le h0pos.le),
        show α j.castSucc / α 0 * (α 0 * α j.castSucc) = α j.castSucc ^ 2 by
          field_simp [h0pos.ne'], Real.sqrt_sq (hpos j).le]
    have hmul_eq : (w j * Real.sqrt (α 0 / α j.castSucc) * s 0) *
          Real.sqrt (α 0 * α j.castSucc) =
        (w 0 * Real.sqrt (α j.castSucc / α 0) * s j.castSucc) *
          Real.sqrt (α 0 * α j.castSucc) := by rw [sub_eq_zero.mp hlin]
    have hclean : w j * α 0 * s 0 = w 0 * α j.castSucc * s j.castSucc := by
      linear_combination hmul_eq - w j * s 0 * hsqrt1 + w 0 * s j.castSucc * hsqrt2
    have hw0 : w 0 ≠ 0 := by rw [hw]; norm_num
    field_simp [hw0, (hpos j).ne']; linear_combination -hclean
  have hs1 := hratio 1 (by decide)
  have hs2 := hratio 2 (by decide)
  have hs3 := hratio 3 (by decide)
  rw [hw] at hs1 hs2 hs3
  simp only [Fin.isValue, eval_sabBilin_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, s] at hs1 hs2 hs3 hs4
  have h1' : x 1 * y 1 = -(α 0 / α 1) * (x 0 * y 0) := by
    have h1'' : x 1 * y 1 = (1 / -1) * (α 0 / α 1) * (x 0 * y 0) := hs1; linarith
  have h2' : (x 0 - x 2) * (y 0 - y 2) = -(α 0 / α 2) * (x 0 * y 0) := by
    have h2'' : (x 0 - x 2) * (y 0 - y 2) = (1 / -1) * (α 0 / α 2) * (x 0 * y 0) := by
      simpa using hs2
    linarith
  have h3' : (x 1 - x 2) * (y 1 - y 2) = (α 0 / α 3) * (x 0 * y 0) := by
    have h3'' : (x 1 - x 2) * (y 1 - y 2) = (-1 / -1) * (α 0 / α 3) * (x 0 * y 0) := by
      simpa using hs3
    linarith
  have hs4' : x 2 * (y 0 - y 1) = (1 / 2 : ℝ) * (x 0 * y 0 + (α 0 / α 1) * (x 0 * y 0) +
      (α 0 / α 2) * (x 0 * y 0) + (α 0 / α 3) * (x 0 * y 0)) := by
    rw [Fin.sum_univ_four] at hs4
    change x 2 * (1 * y 0 - 1 * y 1) = -(1 / 2 : ℝ) * (-1 * (x 0 * y 0) + 1 * (x 1 * y 1) +
      1 * ((x 0 - 1 * x 2) * (y 0 - 1 * y 2)) + -1 * ((x 1 - 1 * x 2) * (y 1 - 1 * y 2))) at hs4
    linear_combination hs4 - 1 / 2 * h1' - 1 / 2 * h2' + 1 / 2 * h3'
  have hrel := eval_sabBilin_relation 1 1 x y
  simp only [eval_sabBilin_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    one_mul, one_pow, mul_one] at hrel
  have hy2 : y 2 * (x 1 - x 0) = -(1 / 2 : ℝ) * (x 0 * y 0 + (α 0 / α 1) * (x 0 * y 0) +
      (α 0 / α 2) * (x 0 * y 0) + (α 0 / α 3) * (x 0 * y 0)) := by
    linear_combination hrel + hs4' + h2' - h3' + h1'
  exact ⟨h1', h2', h3', hs4', hy2⟩

private lemma sab_counterexample_poly_id (x y : Fin 3 → ℝ) :
    let s₀ := x 0 * y 0; let s₁ := x 1 * y 1
    let s₂ := (x 0 - x 2) * (y 0 - y 2); let s₄ := x 2 * (y 0 - y 1)
    ((s₀ - s₄) * x 1 - x 0 * s₁) * ((x 1 - x 0) * s₀ - x 0 * (y 2 * (x 1 - x 0))) =
      s₂ * (x 1 - x 0) * (x 1 * s₀ - x 0 * s₁) := by ring

private lemma sab_counterexample_nonneg {α : Fin 5 → ℝ} (hcone : IsConeSabCoeff 1 1 α)
    (x y : Fin 3 → ℝ) :
    0 ≤ eval (Sum.elim x y) (hessianForm (∑ i : Fin 5, α i • tabBasis 1 1 i)) := by
  have hconv := (isSOSConvex_of_mem_coneSab (⟨α, hcone, rfl⟩ : _ ∈ coneSab 1 1)).convexOn
  simpa only [Submodule.coe_sum, Submodule.coe_smul_of_tower, coe_tabBasisSub] using
    (convexOn_iff_forall_eval_hessianForm_nonneg _).mp hconv x y

/-- **Erratum 4 Counterexample 1 ($D = 0$)**: for `a = 1, b = 1` and `α = ![1, 1, 2, 2, -4 / 3]`,
`α` lies on the lower boundary of `coneSab 1 1` and satisfies `b⁴/α₀ + a⁴/α₁ ≠ b⁴/α₂ + a⁴/α₃`, yet
`b⁴/α₀ + b⁴/α₂ = a⁴/α₁ + a⁴/α₃`, and `hessianForm (∑ i, α i • tabBasis 1 1 i)` is strictly
positive whenever `x₀, x₁, y₀, y₁ ≠ 0`. -/
theorem erratum_nontrivial_zero_counterexample_D_zero :
    let α : Fin 5 → ℝ := ![1, 1, 2, 2, -(4 / 3)]
    IsConeSabCoeff 1 1 α ∧
      (∀ i : Fin 4, 0 < α i.castSucc) ∧
      α 4 = -(4 * 1 ^ 2 * 1 ^ 2) /
        (1 ^ 4 / α 0 + 1 ^ 4 / α 1 + 1 ^ 4 / α 2 + 1 ^ 4 / α 3) ∧
      (1 ^ 4 / α 0 + 1 ^ 4 / α 1 ≠ 1 ^ 4 / α 2 + 1 ^ 4 / α 3) ∧
      (1 ^ 4 / α 0 + 1 ^ 4 / α 2 = 1 ^ 4 / α 1 + 1 ^ 4 / α 3) ∧
      ∀ x y : Fin 3 → ℝ, x 0 ≠ 0 → x 1 ≠ 0 → y 0 ≠ 0 → y 1 ≠ 0 →
        0 < eval (Sum.elim x y) (hessianForm (∑ i : Fin 5, α i • tabBasis 1 1 i)) := by
  let α : Fin 5 → ℝ := ![1, 1, 2, 2, -(4 / 3)]
  have hpos : ∀ i : Fin 4, 0 < α i.castSucc := fun i ↦ by fin_cases i <;> norm_num [α]
  have hcone : IsConeSabCoeff 1 1 α := by rw [isConeSabCoeff_pos_iff hpos]; norm_num [α]
  refine ⟨hcone, hpos, by norm_num [α], by norm_num [α], by norm_num [α],
    fun x y hx0 hx1 hy0 hy1 ↦ lt_of_le_of_ne (sab_counterexample_nonneg hcone x y) fun heq ↦ ?_⟩
  obtain ⟨hs1, hs2, _, hs4, hy2⟩ := sab_counterexample_zero_elim hpos (by norm_num [α]) heq.symm
  norm_num [α] at hs1 hs2 hs4 hy2
  have hid := sab_counterexample_poly_id x y; rw [hs1, hs2, hs4, hy2] at hid
  exact mul_ne_zero (mul_ne_zero hx0 hx1) (pow_ne_zero 2 (mul_ne_zero hx0 hy0))
    (by linear_combination (4 / 3 : ℝ) * hid : x 0 * x 1 * (x 0 * y 0) ^ 2 = 0)

/-- **Erratum 4 Counterexample 2 (vanishing denominator)**: for `a = 1, b = 1` and
`α = ![1, 2, 1, 2, -4 / 3]`, `α` lies on the lower boundary of `coneSab 1 1` and satisfies
`b⁴/α₀ + b⁴/α₂ ≠ a⁴/α₁ + a⁴/α₃`, yet `b⁴/α₀ + a⁴/α₁ = b⁴/α₂ + a⁴/α₃`, and
`hessianForm (∑ i, α i • tabBasis 1 1 i)` is strictly positive whenever `x₀, x₁, y₀, y₁ ≠ 0`. -/
theorem erratum_nontrivial_zero_counterexample_denom_zero :
    let α : Fin 5 → ℝ := ![1, 2, 1, 2, -(4 / 3)]
    IsConeSabCoeff 1 1 α ∧
      (∀ i : Fin 4, 0 < α i.castSucc) ∧
      α 4 = -(4 * 1 ^ 2 * 1 ^ 2) /
        (1 ^ 4 / α 0 + 1 ^ 4 / α 1 + 1 ^ 4 / α 2 + 1 ^ 4 / α 3) ∧
      (1 ^ 4 / α 0 + 1 ^ 4 / α 2 ≠ 1 ^ 4 / α 1 + 1 ^ 4 / α 3) ∧
      (1 ^ 4 / α 0 + 1 ^ 4 / α 1 = 1 ^ 4 / α 2 + 1 ^ 4 / α 3) ∧
      ∀ x y : Fin 3 → ℝ, x 0 ≠ 0 → x 1 ≠ 0 → y 0 ≠ 0 → y 1 ≠ 0 →
        0 < eval (Sum.elim x y) (hessianForm (∑ i : Fin 5, α i • tabBasis 1 1 i)) := by
  let α : Fin 5 → ℝ := ![1, 2, 1, 2, -(4 / 3)]
  have hpos : ∀ i : Fin 4, 0 < α i.castSucc := fun i ↦ by fin_cases i <;> norm_num [α]
  have hcone : IsConeSabCoeff 1 1 α := by rw [isConeSabCoeff_pos_iff hpos]; norm_num [α]
  refine ⟨hcone, hpos, by norm_num [α], by norm_num [α], by norm_num [α],
    fun x y hx0 hx1 hy0 hy1 ↦ lt_of_le_of_ne (sab_counterexample_nonneg hcone x y) fun heq ↦ ?_⟩
  obtain ⟨hs1, hs2, _, hs4, hy2⟩ := sab_counterexample_zero_elim hpos (by norm_num [α]) heq.symm
  norm_num [α] at hs1 hs2 hs4 hy2
  have hs0ne : x 0 * y 0 ≠ 0 := mul_ne_zero hx0 hy0
  have hdiff1 : x 1 - x 0 ≠ 0 := fun h ↦ by rw [h, mul_zero] at hy2; exact hs0ne (by linarith)
  have hdiff2 : 2 * x 1 + x 0 ≠ 0 := fun h ↦ by
    have hmul : x 2 * (x 1 * (x 0 * y 0) - x 0 * (x 1 * y 1)) =
        x 0 * x 1 * (x 2 * (y 0 - y 1)) := by ring
    rw [hs1, hs4] at hmul
    have hzero : (2 * x 1 + x 0) * (x 2 * (x 0 * y 0)) = 3 * (x 0 * x 1 * (x 0 * y 0)) := by
      linear_combination 2 * hmul
    rw [h, zero_mul] at hzero; exact mul_ne_zero (mul_ne_zero hx0 hx1) hs0ne (by linarith)
  have hid := sab_counterexample_poly_id x y; rw [hs1, hs2, hs4, hy2] at hid
  exact mul_ne_zero (mul_ne_zero hdiff1 hdiff2) (pow_ne_zero 2 hs0ne)
    (by linear_combination 4 * hid : (x 1 - x 0) * (2 * x 1 + x 0) * (x 0 * y 0) ^ 2 = 0)

end NontrivialZero

/-! ### Part 4: Unconditional Cone Description (`THM Cone Desc`) and Witnesses -/

section ConeDescriptionTheorem

private lemma nonneg_of_eval_sab_limit {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0)
    {α : Fin 5 → ℝ} (hconv : ∀ x y : Fin 3 → ℝ,
      0 ≤ eval (Sum.elim x y) (hessianForm (∑ i : Fin 5, α i • tabBasis a b i)))
    (x y : ℝ → Fin 3 → ℝ) (v r : Fin 5 → ℝ)
    (hfac : ∀ ε : ℝ, ∀ i : Fin 5,
      eval (Sum.elim (x ε) (y ε)) (sabBilin a b i) = ε * (v i + ε * r i)) :
    0 ≤ dotProduct v (sabGramMatrix a b α *ᵥ v) := by
  let Q : ℝ → ℝ := fun ε ↦
    ∑ i : Fin 5, ∑ j : Fin 5, sabGramMatrix a b α i j * (v i + ε * r i) * (v j + ε * r j)
  have hQ_nonneg : ∀ ε ∈ Set.Ioi (0 : ℝ), 0 ≤ Q ε := fun ε hε ↦ by
    have hge := hconv (x ε) (y ε)
    rw [hessianForm_linearComb_tabBasis_eq_gram ha hb α] at hge
    have heq : eval (Sum.elim (x ε) (y ε)) (∑ i : Fin 5, ∑ j : Fin 5,
          C (sabGramMatrix a b α i j) * sabBilin a b i * sabBilin a b j) = ε ^ 2 * Q ε := by
      simp only [map_sum, map_mul, eval_C, hfac, Q, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    rw [heq] at hge
    exact nonneg_of_mul_nonneg_right hge (sq_pos_of_pos hε)
  have hQ_cont : Continuous Q := by dsimp only [Q]; fun_prop
  have h0le := ge_of_tendsto (hQ_cont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
    (Filter.eventually_of_mem (self_mem_nhdsWithin : Set.Ioi (0 : ℝ) ∈ nhdsWithin 0 (Set.Ioi 0))
      hQ_nonneg)
  have hQ0 : Q 0 = dotProduct v (sabGramMatrix a b α *ᵥ v) := by
    have hsymm := sabGramMatrix_isSymm a b α
    simp only [Q, zero_mul, add_zero, dotProduct, Matrix.mulVec, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
      rw [show sabGramMatrix a b α j i = sabGramMatrix a b α i j from
        congrFun (congrFun hsymm i) j]
      ring
  rwa [hQ0] at h0le

private lemma coneSab_lower_bound_of_pos {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) {α : Fin 5 → ℝ}
    (hpos : ∀ i : Fin 4, 0 < α i.castSucc)
    (hconv : ∀ x y : Fin 3 → ℝ,
      0 ≤ eval (Sum.elim x y) (hessianForm (∑ i : Fin 5, α i • tabBasis a b i))) :
    -(4 * a ^ 2 * b ^ 2) ≤
      α 4 * (b ^ 4 / α 0 + a ^ 4 / α 1 + b ^ 4 / α 2 + a ^ 4 / α 3) := by
  have h0pos : 0 < α 0 := hpos 0; have h1pos : 0 < α 1 := hpos 1
  have h2pos : 0 < α 2 := hpos 2; have h3pos : 0 < α 3 := hpos 3
  let S : ℝ := b ^ 4 / α 0 + a ^ 4 / α 1 + b ^ 4 / α 2 + a ^ 4 / α 3
  let v : Fin 5 → ℝ :=
    ![2 * a * b ^ 3 / α 0, -(2 * a ^ 3 * b / α 1),
      -(2 * a * b ^ 3 / α 2), 2 * a ^ 3 * b / α 3, S]
  have hSpos : 0 < S := by positivity
  have hquad : 0 ≤ dotProduct v (sabGramMatrix a b α *ᵥ v) := by
    by_cases hbal : b ^ 4 / α 0 + b ^ 4 / α 2 = a ^ 4 / α 1 + a ^ 4 / α 3
    · let u₀ := 2 * a * b ^ 3 / α 0; let u₂ := S / b
      let v₁ := -(2 * a ^ 3 * b / α 1); let v₂ := (-(2 * a ^ 3 * b / α 1) - 2 * a ^ 3 * b / α 3) / b
      let x : ℝ → Fin 3 → ℝ := fun ε ↦ ![ε * u₀, 1, ε * u₂]
      let y : ℝ → Fin 3 → ℝ := fun ε ↦ ![1, ε * v₁, ε * v₂]
      let r : Fin 5 → ℝ := ![0, 0, -a * v₂ * (u₀ - a * u₂), -b * u₂ * (v₁ - b * v₂), -a * u₂ * v₁]
      refine nonneg_of_eval_sab_limit ha hb hconv x y v r fun ε i ↦ ?_
      fin_cases i
      · dsimp [x, y, r, v]; simp [u₀]
      · dsimp [x, y, r, v]; simp [v₁]
      · rw [eval_sabBilin_apply]; dsimp [x, y, r, v]
        have hS2 : S = 2 * (b ^ 4 / α 0 + b ^ 4 / α 2) := by dsimp [S]; linarith
        have hu2 : u₀ - a * u₂ = -(2 * a * b ^ 3 / α 2) := by
          dsimp [u₀, u₂]; rw [hS2]; field_simp [hb]; ring
        rw [← hu2]; ring
      · rw [eval_sabBilin_apply]; dsimp [x, y, r, v]
        have hv2 : v₁ - b * v₂ = 2 * a ^ 3 * b / α 3 := by dsimp [v₁, v₂]; field_simp [hb]; ring
        rw [← hv2]; ring
      · rw [eval_sabBilin_apply]; dsimp [x, y, r, v]
        have hbu2 : b * u₂ = S := by dsimp [u₂]; field_simp [hb]
        rw [← hbu2]; ring
    · by_cases halt : b ^ 4 / α 0 + a ^ 4 / α 1 = b ^ 4 / α 2 + a ^ 4 / α 3
      · let u₀ := 2 * b ^ 3 / α 0; let u₁ := -(2 * a ^ 3 / α 1)
        let v₀ := 2 * b ^ 3 / α 2; let v₁ := -(2 * a ^ 3 / α 3)
        let x : ℝ → Fin 3 → ℝ := fun ε ↦ ![ε * u₀, ε * u₁, 1]
        let y : ℝ → Fin 3 → ℝ := fun ε ↦ ![a + ε * v₀, b + ε * v₁, 1]
        let r : Fin 5 → ℝ := ![u₀ * v₀, u₁ * v₁, u₀ * v₀, u₁ * v₁, 0]
        refine nonneg_of_eval_sab_limit ha hb hconv x y v r fun ε i ↦ ?_
        fin_cases i
        · dsimp [x, y, r, v]; simp [u₀]; ring
        · dsimp [x, y, r, v]; simp [u₁]; ring
        · dsimp [x, y, r, v]; simp [v₀]; ring
        · dsimp [x, y, r, v]; simp [v₁]; ring
        · rw [eval_sabBilin_apply]; dsimp [x, y, r, v]
          have hS2 : b * v₀ - a * v₁ = S := by
            have hS_eq : S = 2 * (b ^ 4 / α 2 + a ^ 4 / α 3) := by dsimp [S]; linarith
            dsimp [v₀, v₁]; rw [hS_eq]; ring
          rw [← hS2]; ring
      · obtain ⟨x, y, -, -, -, -, hs⟩ :=
          exists_eval_sabBilin_eq_nullVec ha hb (α := fun i ↦ α i.castSucc) hpos halt hbal
        have hs' : ∀ i : Fin 5, eval (Sum.elim x y) (sabBilin a b i) = v i := fun i ↦ by
          simpa [S, v] using hs i
        have hge := hconv x y
        rw [hessianForm_linearComb_tabBasis_eq_gram ha hb α,
          eval_gram_eq_dotProduct_mulVec a b α x y v hs'] at hge
        exact hge
  rw [sabGramMatrix_mulVec_nullVec ha hb hpos] at hquad
  have h12S : 0 < 12 * S := by positivity
  have h0le : 0 ≤ 4 * a ^ 2 * b ^ 2 + α 4 * S := nonneg_of_mul_nonneg_right hquad h12S
  linarith

private lemma faceTab_coeff_signs {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) {α : Fin 5 → ℝ}
    (hconv : ∀ x y : Fin 3 → ℝ,
      0 ≤ eval (Sum.elim x y) (hessianForm (∑ i : Fin 5, α i • tabBasis a b i))) :
    (∀ i : Fin 4, 0 ≤ α i.castSucc) ∧ α 4 ≤ 0 ∧
      (∀ i : Fin 4, α i.castSucc = 0 → α 4 = 0) := by
  have hev : ∀ x₀ x₁ x₂ y₀ y₁ y₂ : ℝ,
      0 ≤ 12 * α 0 * (x₀ * y₀) ^ 2 + 12 * α 1 * (x₁ * y₁) ^ 2 +
        12 * α 2 * ((x₀ - a * x₂) * (y₀ - a * y₂)) ^ 2 +
        12 * α 3 * ((x₁ - b * x₂) * (y₁ - b * y₂)) ^ 2 +
        α 4 * (2 * x₂ ^ 2 * (b * y₀ - a * y₁) ^ 2 +
          8 * x₂ * (b * x₀ - a * x₁) * y₂ * (b * y₀ - a * y₁) +
          2 * (b * x₀ - a * x₁) ^ 2 * y₂ ^ 2) := fun x₀ x₁ x₂ y₀ y₁ y₂ ↦ by
    have hge := hconv ![x₀, x₁, x₂] ![y₀, y₁, y₂]
    obtain ⟨h0, h1, h2, h3, h4⟩ := eval_hessianForm_tabBasis a b ![x₀, x₁, x₂] ![y₀, y₁, y₂]
    rw [hessianForm_sum, map_sum] at hge
    simp_rw [hessianForm_smul, smul_eq_C_mul, map_mul, eval_C] at hge
    rw [Fin.sum_univ_five, h0, h1, h2, h3, h4] at hge
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hge
    linarith
  have h4le : α 4 ≤ 0 := by
    have ht := hev 0 b 1 a 0 1; have hpos : 0 < 4 * a ^ 2 * b ^ 2 := by positivity
    nlinarith [show -(4 * a ^ 2 * b ^ 2) * α 4 ≥ 0 by linear_combination ht]
  have hr3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h13 : 0 < 1 + Real.sqrt 3 := by positivity
  have h13' : (-1 - Real.sqrt 3) ≠ 0 := by linarith [Real.sqrt_nonneg 3]
  have ha3 : 0 ≤ α 3 := by
    have ht := hev 0 ((2 + Real.sqrt 3) * b) 1 a 0 1
    have hpos : 0 < 12 * ((1 + Real.sqrt 3) * b ^ 2) ^ 2 := by positivity
    nlinarith [show 12 * ((1 + Real.sqrt 3) * b ^ 2) ^ 2 * α 3 ≥ 0 by
      linear_combination ht + (2 * a ^ 2 * b ^ 2 * α 4) * hr3]
  have ha2 : 0 ≤ α 2 := by
    have ht := hev ((2 + Real.sqrt 3) * a) 0 1 0 b 1
    have hpos : 0 < 12 * ((1 + Real.sqrt 3) * a ^ 2) ^ 2 := by positivity
    nlinarith [show 12 * ((1 + Real.sqrt 3) * a ^ 2) ^ 2 * α 2 ≥ 0 by
      linear_combination ht + (2 * a ^ 2 * b ^ 2 * α 4) * hr3]
  have ha1 : 0 ≤ α 1 := by
    have ht := hev a ((-1 - Real.sqrt 3) * b) 1 0 b 1
    have hpos : 0 < 12 * ((-1 - Real.sqrt 3) * b ^ 2) ^ 2 := by positivity
    nlinarith [show 12 * ((-1 - Real.sqrt 3) * b ^ 2) ^ 2 * α 1 ≥ 0 by
      linear_combination ht + (2 * a ^ 2 * b ^ 2 * α 4) * hr3]
  have ha0 : 0 ≤ α 0 := by
    have ht := hev ((-1 - Real.sqrt 3) * a) b 1 a 0 1
    have hpos : 0 < 12 * ((-1 - Real.sqrt 3) * a ^ 2) ^ 2 := by positivity
    nlinarith [show 12 * ((-1 - Real.sqrt 3) * a ^ 2) ^ 2 * α 0 ≥ 0 by
      linear_combination ht + (2 * a ^ 2 * b ^ 2 * α 4) * hr3]
  refine ⟨fun i ↦ by fin_cases i <;> assumption, h4le, fun i hi ↦ ?_⟩
  have hz0 : ∀ c : ℝ, 0 < c → 0 ≤ α 4 * c → α 4 = 0 := fun c hc h ↦
    le_antisymm h4le (nonneg_of_mul_nonneg_left h hc)
  fin_cases i
  · have ht := hev a b 1 1 0 1; rw [show α 0 = 0 from hi] at ht
    exact hz0 (2 * b ^ 2) (by positivity) (by linear_combination ht)
  · have ht := hev a b 1 0 1 1; rw [show α 1 = 0 from hi] at ht
    exact hz0 (2 * a ^ 2) (by positivity) (by linear_combination ht)
  · have ht := hev 0 0 1 1 0 0; rw [show α 2 = 0 from hi] at ht
    exact hz0 (2 * b ^ 2) (by positivity) (by linear_combination ht)
  · have ht := hev 0 0 1 0 1 0; rw [show α 3 = 0 from hi] at ht
    exact hz0 (2 * a ^ 2) (by positivity) (by linear_combination ht)

/-- **Theorem `THM Cone Desc` (first claim)**: for `a ≠ 0` and `b ≠ 0`, the exposed face
`faceTab a b` equals the explicit cone `coneSab a b`. -/
theorem faceTab_eq_coneSab {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) :
    (faceTab a b : Set (MvPolynomial.homogeneousSubmodule (Fin 3) ℝ 4)) = coneSab a b := by
  ext p; rw [SetLike.mem_coe, mem_coneSab_iff]
  constructor
  · intro hp
    obtain ⟨α, rfl⟩ := exists_coeff_eq_of_mem_subspaceL ha hb
      (span_faceTab_le_subspaceL a b (Submodule.subset_span hp))
    have hconv : ∀ x y : Fin 3 → ℝ,
        0 ≤ eval (Sum.elim x y) (hessianForm (∑ i : Fin 5, α i • tabBasis a b i)) := by
      have hc := (convexOn_iff_forall_eval_hessianForm_nonneg _).mp
        (faceTab_le_convexFormCone a b hp)
      simpa only [Submodule.coe_sum, Submodule.coe_smul_of_tower, coe_tabBasisSub] using hc
    obtain ⟨hnn, h4le, hz⟩ := faceTab_coeff_signs ha hb hconv
    refine ⟨α, ?_, rfl⟩
    rw [isConeSabCoeff_iff]
    exact ⟨hnn, h4le, hz, fun hpos ↦ coneSab_lower_bound_of_pos ha hb hpos hconv⟩
  · rintro ⟨α, hα, rfl⟩
    have hconv : (∑ i : Fin 5, α i • tabBasisSub a b i) ∈ convexFormCone (Fin 3) 4 := by
      rw [mem_convexFormCone_iff]
      simpa only [Submodule.coe_sum, Submodule.coe_smul_of_tower, coe_tabBasisSub] using
        (isSOSConvex_linearComb_tabBasis_of_isConeSabCoeff hα).convexOn
    have hu1 : eval (Sum.elim (Pi.single 0 1) (Pi.single 1 1))
        (hessianForm (∑ i : Fin 5, α i • tabBasis a b i)) = 0 := by
      rw [hessianForm_linearComb_tabBasis_eq_gram ha hb α]; simp [eval_sabBilin_u1]
    have hu2 : eval (Sum.elim (Pi.single 2 1) ![a, b, 1])
        (hessianForm (∑ i : Fin 5, α i • tabBasis a b i)) = 0 := by
      rw [hessianForm_linearComb_tabBasis_eq_gram ha hb α]; simp [eval_sabBilin_u2]
    rw [mem_faceTab_iff, mem_faceU1_iff]
    simpa only [Submodule.coe_sum, Submodule.coe_smul_of_tower, coe_tabBasisSub] using
      ⟨⟨hconv, hu1⟩, hu2⟩

/-- **Theorem `THM Cone Desc` (second claim)**: for `a ≠ 0` and `b ≠ 0`, every form in
`faceTab a b` is SOS-convex. -/
theorem isSOSConvex_of_mem_faceTab {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0)
    {p : MvPolynomial.homogeneousSubmodule (Fin 3) ℝ 4} (hp : p ∈ faceTab a b) :
    IsSOSConvex p.1 :=
  isSOSConvex_of_mem_coneSab (by rwa [← faceTab_eq_coneSab ha hb])

/-- For `a ≠ 0` and `b ≠ 0`, the exposed face `faceTab a b` is contained in the SOS-convex cone
`sosConvexFormCone (Fin 3) 4`. -/
theorem faceTab_le_sosConvexFormCone {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) :
    faceTab a b ≤ sosConvexFormCone (Fin 3) 4 :=
  fun _ hp ↦ isSOSConvex_of_mem_faceTab ha hb hp

/-- Positive `[Nontrivial]` witness: `q₀ + q₁ + q₂ + q₃ - q₄` is nonzero, lies on the curved
lower boundary of `faceTab 1 1` (and `coneSab 1 1`), and is SOS-convex. -/
theorem tabBasisSub_witness_mem_faceTab :
    let α : Fin 5 → ℝ := ![1, 1, 1, 1, -1]
    let p : MvPolynomial.homogeneousSubmodule (Fin 3) ℝ 4 := ∑ i : Fin 5, α i • tabBasisSub 1 1 i
    p ≠ 0 ∧ p ∈ coneSab 1 1 ∧ p ∈ faceTab 1 1 ∧ IsSOSConvex p.1 := by
  let α : Fin 5 → ℝ := ![1, 1, 1, 1, -1]
  have hpne : (∑ i : Fin 5, α i • tabBasisSub 1 1 i) ≠ 0 := fun h0 ↦ by
    have hc := (Fintype.linearIndependent_iff.mp
      (tabBasisSub_linearIndependent (a := 1) (b := 1) one_ne_zero one_ne_zero)) α h0 0
    norm_num [α] at hc
  have hcone : (∑ i : Fin 5, α i • tabBasisSub 1 1 i) ∈ coneSab 1 1 := ⟨α, by
    rw [isConeSabCoeff_pos_iff (fun i ↦ by fin_cases i <;> norm_num [α])]; norm_num [α], rfl⟩
  have hface : (∑ i : Fin 5, α i • tabBasisSub 1 1 i) ∈ faceTab 1 1 := by
    rw [← SetLike.mem_coe, faceTab_eq_coneSab one_ne_zero one_ne_zero]; exact hcone
  exact ⟨hpne, hcone, hface, isSOSConvex_of_mem_coneSab hcone⟩

/-- Negative witness (zero-weight edge violation): `tabBasisSub 1 1 0 - tabBasisSub 1 1 4` lies
in neither `faceTab 1 1` nor `coneSab 1 1`. -/
theorem tabBasisSub_sub_four_not_mem_faceTab :
    let p : MvPolynomial.homogeneousSubmodule (Fin 3) ℝ 4 :=
      tabBasisSub 1 1 0 - tabBasisSub 1 1 4
    p ∉ faceTab 1 1 ∧ p ∉ coneSab 1 1 := by
  let p : MvPolynomial.homogeneousSubmodule (Fin 3) ℝ 4 := tabBasisSub 1 1 0 - tabBasisSub 1 1 4
  have hnot_face : p ∉ faceTab 1 1 := fun hp ↦ by
    have hconv := (convexOn_iff_forall_eval_hessianForm_nonneg p.1).mp
      (faceTab_le_convexFormCone 1 1 hp) ![1, 1, 1] ![0, 1, 1]
    obtain ⟨h0, _, _, _, h4⟩ := eval_hessianForm_tabBasis 1 1 ![1, 1, 1] ![0, 1, 1]
    rw [show p.1 = tabBasis 1 1 0 - tabBasis 1 1 4 by simp [p], hessianForm_sub, map_sub, h0, h4]
      at hconv
    norm_num at hconv
  refine ⟨hnot_face, fun hcone ↦ hnot_face ?_⟩
  rwa [← SetLike.mem_coe, faceTab_eq_coneSab one_ne_zero one_ne_zero]

/-- Negative witness (lower-bound violation): `q₀ + q₁ + q₂ + q₃ - 2 • q₄` has positive
quartic weights yet violates `-4 ≤ α₄ S`, so it lies in neither `faceTab 1 1` nor `coneSab 1 1`. -/
theorem tabBasisSub_exceed_bound_not_mem_faceTab :
    let α : Fin 5 → ℝ := ![1, 1, 1, 1, -2]
    let p : MvPolynomial.homogeneousSubmodule (Fin 3) ℝ 4 := ∑ i : Fin 5, α i • tabBasisSub 1 1 i
    p ∉ faceTab 1 1 ∧ p ∉ coneSab 1 1 := by
  let α : Fin 5 → ℝ := ![1, 1, 1, 1, -2]
  have hnot_cone : (∑ i : Fin 5, α i • tabBasisSub 1 1 i) ∉ coneSab 1 1 := by
    rintro ⟨β, hβ, hpβ⟩
    have hsub : ∑ i : Fin 5, (α i - β i) • tabBasisSub 1 1 i = 0 := by
      simp_rw [sub_smul, Finset.sum_sub_distrib]; exact sub_eq_zero.mpr hpβ
    have heq := (Fintype.linearIndependent_iff.mp
      (tabBasisSub_linearIndependent (a := 1) (b := 1) one_ne_zero one_ne_zero)) _ hsub
    have hαβ : α = β := funext fun i ↦ sub_eq_zero.mp (heq i)
    rw [← hαβ, isConeSabCoeff_pos_iff (fun i ↦ by fin_cases i <;> norm_num [α])] at hβ
    norm_num [α] at hβ
  refine ⟨fun hface ↦ hnot_cone ?_, hnot_cone⟩
  rwa [← SetLike.mem_coe, faceTab_eq_coneSab one_ne_zero one_ne_zero] at hface

end ConeDescriptionTheorem

end Papers.arxiv_2404_14440
