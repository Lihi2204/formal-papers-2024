module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ryan P. Creedon, "Existence of All Wilton
   Ripples of the Kawahara Equation", arXiv:2411.13508 (arXiv:2411.13508v2),
   https://arxiv.org/abs/2411.13508, DOI: https://doi.org/10.1007/s00021-026-01014-9. Original
   paper copyright (c) 2026 Ryan P. Creedon, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original author is
   implied. See README.md. -/

public import Papers.arxiv_2411_13508.BifurcationSetup

/-!
# Kawahara Equation: Cubic Bifurcation Expansion and Analytic Branch for $K \ge 4$

Cubic Taylor expansion of the reduced bifurcation map $\tilde{\mathcal{B}}$ in the high-harmonic
regime $K \ge 4$, weighted rescaling $\tilde{\tilde{\mathcal{B}}}$ via `Bifurcation.dividedPow 3`,
uniqueness of the real root $(0, -v_{3,0,0}(K))$ of the leading polynomial $P_K$, and existence and
local uniqueness of the real-analytic Wilton ripple branch `(kHighBranchB, kHighBranchCr)` solving
`kawaharaOp K = 0` with $H^\infty_{\mathrm{per,even}}$ regularity. All results are proved under
standard Lean axioms.

## Main declarations

- **Leading cubic coefficients and algebraic identities**: `Papers.arxiv_2411_13508.v300`,
  `Papers.arxiv_2411_13508.w210`, `Papers.arxiv_2411_13508.w030`,
  `Papers.arxiv_2411_13508.neg_v300_eq`, `Papers.arxiv_2411_13508.sym_inv_expr_w210`,
  `Papers.arxiv_2411_13508.v300_sub_w210_eq`, `Papers.arxiv_2411_13508.v300_sub_w210_pos`,
  `Papers.arxiv_2411_13508.w030_sub_w210_neg`, `Papers.arxiv_2411_13508.termT1_ge_four`,
  `Papers.arxiv_2411_13508.termT2_ur2Quad_ge_four_one`,
  `Papers.arxiv_2411_13508.termT2_ur2Quad_ge_four_K`,
  `Papers.arxiv_2411_13508.isBigO_tildeB_ge_four_sub`.
- **Rescaled bifurcation map and $K \ge 4$ branch**: `Papers.arxiv_2411_13508.rescaleK`,
  `Papers.arxiv_2411_13508.tildeTildeBK`, `Papers.arxiv_2411_13508.limitPK`,
  `Papers.arxiv_2411_13508.limitPK_real_roots_eq`, `Papers.arxiv_2411_13508.kHighBranchB`,
  `Papers.arxiv_2411_13508.kHighBranchCr`, `Papers.arxiv_2411_13508.kHighBranch_analyticAt`,
  `Papers.arxiv_2411_13508.kHighBranch_zero`,
  `Papers.arxiv_2411_13508.kHighBranch_local_unique`, `Papers.arxiv_2411_13508.uKHigh`,
  `Papers.arxiv_2411_13508.cKHigh`, `Papers.arxiv_2411_13508.kHighBranch_solves_kawaharaOp`.

## Source correspondence

In `Kawahara_Wilton_Ripples_v2.tex` (`arXiv:2411.13508v2`):
- Section 2.3.3 (`\label{KT2_exp_final}`--`\label{uK}`): `Papers.arxiv_2411_13508.v300`,
  `Papers.arxiv_2411_13508.w210`, `Papers.arxiv_2411_13508.w030`,
  `Papers.arxiv_2411_13508.isBigO_tildeB_ge_four_sub`,
  `Papers.arxiv_2411_13508.tildeTildeBK`, `Papers.arxiv_2411_13508.limitPK_real_roots_eq`,
  `Papers.arxiv_2411_13508.kHighBranchB`, `Papers.arxiv_2411_13508.kHighBranchCr`,
  `Papers.arxiv_2411_13508.uKHigh`, `Papers.arxiv_2411_13508.cKHigh`,
  `Papers.arxiv_2411_13508.kHighBranch_solves_kawaharaOp`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Bifurcation Filter MeasureTheory Set Topology
open TauCeti (CircleSobolev)
open AddCircle (EvenCircleSobolev)
open scoped ContDiff Real

namespace Papers.arxiv_2411_13508

local instance instFactTwoPiPosHighK : Fact (0 < 2 * π) := ⟨Real.two_pi_pos⟩
local instance instFactHalfLtFourHighK : Fact ((1 / 2 : ℝ) < 4) := ⟨by norm_num⟩

/-! ### 1. Leading Cubic Expansion and Algebraic Identities for `K ≥ 4` -/

section ExpansionHighK

/-- Leading cubic $a^3$ coefficient $v_{3,0,0}(K)$ in the reduced bifurcation expansion for
$K \ge 4$. -/
@[expose] def v300 (K : ℕ) : ℝ :=
  -((K : ℝ) ^ 2 + 1) * (5 * (K : ℝ) ^ 2 - 24) / (6 * (K : ℝ) ^ 2 * ((K : ℝ) ^ 2 - 4))

/-- Mixed cubic coefficient $v_{1,2,0}(K) = w_{2,1,0}(K)$ in the reduced bifurcation expansion
for $K \ge 4$. -/
@[expose] def w210 (K : ℕ) : ℝ :=
  -((K : ℝ) ^ 2 + 1) * (4 * (K : ℝ) ^ 4 - 27 * (K : ℝ) ^ 2 + 4) /
    ((K : ℝ) ^ 2 * ((K : ℝ) ^ 2 - 4) * (4 * (K : ℝ) ^ 2 - 1))

/-- Cubic $b^3$ coefficient $w_{0,3,0}(K)$ in the reduced bifurcation expansion for $K \ge 4$. -/
@[expose] def w030 (K : ℕ) : ℝ :=
  -((K : ℝ) ^ 2 + 1) * (24 * (K : ℝ) ^ 2 - 5) /
    (6 * (K : ℝ) ^ 2 * (4 * (K : ℝ) ^ 2 - 1))

/-- Definitional unfolding of `v300`. -/
theorem v300_def (K : ℕ) :
    v300 K = -((K : ℝ) ^ 2 + 1) * (5 * (K : ℝ) ^ 2 - 24) /
      (6 * (K : ℝ) ^ 2 * ((K : ℝ) ^ 2 - 4)) := rfl

/-- Definitional unfolding of `w210`. -/
theorem w210_def (K : ℕ) :
    w210 K = -((K : ℝ) ^ 2 + 1) * (4 * (K : ℝ) ^ 4 - 27 * (K : ℝ) ^ 2 + 4) /
      ((K : ℝ) ^ 2 * ((K : ℝ) ^ 2 - 4) * (4 * (K : ℝ) ^ 2 - 1)) := rfl

/-- Definitional unfolding of `w030`. -/
theorem w030_def (K : ℕ) :
    w030 K = -((K : ℝ) ^ 2 + 1) * (24 * (K : ℝ) ^ 2 - 5) /
      (6 * (K : ℝ) ^ 2 * (4 * (K : ℝ) ^ 2 - 1)) := rfl

/-- Explicit rational formula for the leading rescaled wave-speed correction `-v300 K`. -/
theorem neg_v300_eq (K : ℕ) :
    -v300 K = ((K : ℝ) ^ 2 + 1) * (5 * (K : ℝ) ^ 2 - 24) /
      (6 * (K : ℝ) ^ 2 * ((K : ℝ) ^ 2 - 4)) := by
  rw [v300_def]; ring

private lemma sym_inv_expr_v300 {K : ℕ} (hK : 4 ≤ K) :
    -((baseSpeed K)⁻¹ + (2 * shiftedLinSymbol K 2)⁻¹) = v300 K := by
  have hKr : (4 : ℝ) ≤ K := by exact_mod_cast hK
  have hKr2 : (16 : ℝ) ≤ (K : ℝ) ^ 2 := by nlinarith
  have hden0 : (K : ℝ) ^ 2 ≠ 0 := by positivity
  have hden2 : (K : ℝ) ^ 2 - 4 ≠ 0 := by linarith
  have hs2 : shiftedLinSymbol K 2 = -3 * ((K : ℝ) ^ 2 - 4) / (1 + (K : ℝ) ^ 2) := by
    rw [shiftedLinSymbol_def]; norm_num
  have h1 : (baseSpeed K)⁻¹ = (1 + (K : ℝ) ^ 2) / (K : ℝ) ^ 2 := by
    rw [baseSpeed_eq, inv_div]
  have h2 : (2 * shiftedLinSymbol K 2)⁻¹ = (1 + (K : ℝ) ^ 2) / (-6 * ((K : ℝ) ^ 2 - 4)) := by
    rw [hs2, show 2 * (-3 * ((K : ℝ) ^ 2 - 4) / (1 + (K : ℝ) ^ 2)) =
      (-6 * ((K : ℝ) ^ 2 - 4)) / (1 + (K : ℝ) ^ 2) by ring, inv_div]
  rw [h1, h2, v300_def, div_add_div _ _ hden0 (mul_ne_zero (by norm_num) hden2),
    ← neg_div, div_eq_div_iff (mul_ne_zero hden0 (mul_ne_zero (by norm_num) hden2))
      (mul_ne_zero (mul_ne_zero (by norm_num) hden0) hden2)]
  ring

/-- Spectral-symbol inverse sum identity expressing `w210 K` in terms of `baseSpeed K` and
`shiftedLinSymbol K` at frequencies `K - 1` and `K + 1` for `K ≥ 4`. -/
theorem sym_inv_expr_w210 {K : ℕ} (hK : 4 ≤ K) :
    -((baseSpeed K)⁻¹ + (shiftedLinSymbol K ((K - 1 : ℕ) : ℤ))⁻¹ +
      (shiftedLinSymbol K ((K + 1 : ℕ) : ℤ))⁻¹) = w210 K := by
  have hKr : (4 : ℝ) ≤ K := by exact_mod_cast hK
  have hKr2 : (16 : ℝ) ≤ (K : ℝ) ^ 2 := by nlinarith
  have hKm : ((K - 1 : ℕ) : ℤ) = (K : ℤ) - 1 := by omega
  have hKp : ((K + 1 : ℕ) : ℤ) = (K : ℤ) + 1 := by omega
  have hden0 : (K : ℝ) ≠ 0 := by linarith
  have hden2 : (K : ℝ) ^ 2 - 4 ≠ 0 := by linarith
  have hden3 : 4 * (K : ℝ) ^ 2 - 1 ≠ 0 := by linarith
  have hdenKm : -((K : ℝ) * ((K : ℝ) - 2) * (2 * (K : ℝ) - 1)) ≠ 0 := by
    have h1 : (K : ℝ) - 2 ≠ 0 := by linarith
    have h2 : 2 * (K : ℝ) - 1 ≠ 0 := by linarith
    exact neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero hden0 h1) h2)
  have hdenKp : (K : ℝ) * ((K : ℝ) + 2) * (2 * (K : ℝ) + 1) ≠ 0 := by positivity
  have hsKm : shiftedLinSymbol K ((K - 1 : ℕ) : ℤ) =
      -((K : ℝ) * ((K : ℝ) - 2) * (2 * (K : ℝ) - 1)) / (1 + (K : ℝ) ^ 2) := by
    rw [hKm, shiftedLinSymbol_def]; push_cast; ring
  have hsKp : shiftedLinSymbol K ((K + 1 : ℕ) : ℤ) =
      ((K : ℝ) * ((K : ℝ) + 2) * (2 * (K : ℝ) + 1)) / (1 + (K : ℝ) ^ 2) := by
    rw [hKp, shiftedLinSymbol_def]; push_cast; ring
  have h1 : (baseSpeed K)⁻¹ = (1 + (K : ℝ) ^ 2) / (K : ℝ) ^ 2 := by
    rw [baseSpeed_eq, inv_div]
  have h2 : (shiftedLinSymbol K ((K - 1 : ℕ) : ℤ))⁻¹ =
      (1 + (K : ℝ) ^ 2) / (-((K : ℝ) * ((K : ℝ) - 2) * (2 * (K : ℝ) - 1))) := by
    rw [hsKm, inv_div]
  have h3 : (shiftedLinSymbol K ((K + 1 : ℕ) : ℤ))⁻¹ =
      (1 + (K : ℝ) ^ 2) / ((K : ℝ) * ((K : ℝ) + 2) * (2 * (K : ℝ) + 1)) := by
    rw [hsKp, inv_div]
  have hd0 : (K : ℝ) ^ 2 ≠ 0 := by positivity
  have hdw : (K : ℝ) ^ 2 * ((K : ℝ) ^ 2 - 4) * (4 * (K : ℝ) ^ 2 - 1) ≠ 0 :=
    mul_ne_zero (mul_ne_zero hd0 hden2) hden3
  rw [h1, h2, h3, w210_def, div_add_div _ _ hd0 hdenKm,
    div_add_div _ _ (mul_ne_zero hd0 hdenKm) hdenKp, ← neg_div,
    div_eq_div_iff (mul_ne_zero (mul_ne_zero hd0 hdenKm) hdenKp) hdw]
  ring

private lemma sym_inv_expr_w030 {K : ℕ} (hK : 4 ≤ K) :
    -((baseSpeed K)⁻¹ + (2 * shiftedLinSymbol K ((2 * K : ℕ) : ℤ))⁻¹) = w030 K := by
  have hKr : (4 : ℝ) ≤ K := by exact_mod_cast hK
  have hKr2 : (16 : ℝ) ≤ (K : ℝ) ^ 2 := by nlinarith
  have hden0 : (K : ℝ) ^ 2 ≠ 0 := by positivity
  have hden3 : 4 * (K : ℝ) ^ 2 - 1 ≠ 0 := by linarith
  have hs2K : shiftedLinSymbol K ((2 * K : ℕ) : ℤ) =
      3 * (K : ℝ) ^ 2 * (4 * (K : ℝ) ^ 2 - 1) / (1 + (K : ℝ) ^ 2) := by
    rw [shiftedLinSymbol_def]; push_cast; ring
  have h1 : (baseSpeed K)⁻¹ = (1 + (K : ℝ) ^ 2) / (K : ℝ) ^ 2 := by
    rw [baseSpeed_eq, inv_div]
  have h2 : (2 * shiftedLinSymbol K ((2 * K : ℕ) : ℤ))⁻¹ =
      (1 + (K : ℝ) ^ 2) / (6 * (K : ℝ) ^ 2 * (4 * (K : ℝ) ^ 2 - 1)) := by
    rw [hs2K, show 2 * (3 * (K : ℝ) ^ 2 * (4 * (K : ℝ) ^ 2 - 1) / (1 + (K : ℝ) ^ 2)) =
      (6 * (K : ℝ) ^ 2 * (4 * (K : ℝ) ^ 2 - 1)) / (1 + (K : ℝ) ^ 2) by ring, inv_div]
  have hd2 : 6 * (K : ℝ) ^ 2 * (4 * (K : ℝ) ^ 2 - 1) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) hden0) hden3
  rw [h1, h2, w030_def, div_add_div _ _ hden0 hd2, ← neg_div,
    div_eq_div_iff (mul_ne_zero hden0 hd2) hd2]
  ring

/-- Factored rational identity for the cubic-coefficient difference `v300 K - w210 K` when
`K ≥ 4`. -/
theorem v300_sub_w210_eq {K : ℕ} (hK : 4 ≤ K) :
    v300 K - w210 K =
      ((K : ℝ) ^ 2 + 1) * (4 * (K : ℝ) ^ 2 - 61) /
        (6 * ((K : ℝ) ^ 2 - 4) * (4 * (K : ℝ) ^ 2 - 1)) := by
  have hKr : (4 : ℝ) ≤ K := by exact_mod_cast hK
  have hKr2 : (16 : ℝ) ≤ (K : ℝ) ^ 2 := by nlinarith
  have hden0 : (K : ℝ) ^ 2 ≠ 0 := by positivity
  have hden2 : (K : ℝ) ^ 2 - 4 ≠ 0 := by linarith
  have hden3 : 4 * (K : ℝ) ^ 2 - 1 ≠ 0 := by linarith
  have hd1 : 6 * (K : ℝ) ^ 2 * ((K : ℝ) ^ 2 - 4) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) hden0) hden2
  have hd2 : (K : ℝ) ^ 2 * ((K : ℝ) ^ 2 - 4) * (4 * (K : ℝ) ^ 2 - 1) ≠ 0 :=
    mul_ne_zero (mul_ne_zero hden0 hden2) hden3
  have hd3 : 6 * ((K : ℝ) ^ 2 - 4) * (4 * (K : ℝ) ^ 2 - 1) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) hden2) hden3
  rw [v300_def, w210_def, div_sub_div _ _ hd1 hd2, div_eq_div_iff (mul_ne_zero hd1 hd2) hd3]
  ring

/-- Strict positivity `0 < v300 K - w210 K` for every `K ≥ 4`. -/
theorem v300_sub_w210_pos {K : ℕ} (hK : 4 ≤ K) : 0 < v300 K - w210 K := by
  rw [v300_sub_w210_eq hK]
  have hKr : (4 : ℝ) ≤ K := by exact_mod_cast hK
  have hKr2 : (16 : ℝ) ≤ (K : ℝ) ^ 2 := by nlinarith
  exact div_pos (mul_pos (by positivity) (by linarith))
    (mul_pos (mul_pos (by norm_num) (by linarith)) (by linarith))

/-- Strict negativity `w030 K - w210 K < 0` for every `K ≥ 4`. -/
theorem w030_sub_w210_neg {K : ℕ} (hK : 4 ≤ K) : w030 K - w210 K < 0 := by
  have hKr : (4 : ℝ) ≤ K := by exact_mod_cast hK
  have hKr2 : (16 : ℝ) ≤ (K : ℝ) ^ 2 := by nlinarith
  have hden0 : (K : ℝ) ≠ 0 := by linarith
  have hden2 : (K : ℝ) ^ 2 - 4 ≠ 0 := by linarith
  have hden3 : 4 * (K : ℝ) ^ 2 - 1 ≠ 0 := by linarith
  have heq : w030 K - w210 K =
      -(((K : ℝ) ^ 2 + 1) * (61 * (K : ℝ) ^ 2 - 4)) /
        (6 * (K : ℝ) ^ 2 * ((K : ℝ) ^ 2 - 4) * (4 * (K : ℝ) ^ 2 - 1)) := by
    rw [w030_def, w210_def]; field_simp; ring
  rw [heq]
  have hnum : -(((K : ℝ) ^ 2 + 1) * (61 * (K : ℝ) ^ 2 - 4)) < 0 :=
    neg_lt_zero.mpr (mul_pos (by positivity) (by linarith))
  have hden : 0 < 6 * (K : ℝ) ^ 2 * ((K : ℝ) ^ 2 - 4) * (4 * (K : ℝ) ^ 2 - 1) :=
    mul_pos (mul_pos (by positivity) (by linarith)) (by linarith)
  exact div_neg_of_neg_of_pos hnum hden

private lemma cosCoeffCLM_cosMode_mul_cosMode (j l m : ℕ) :
    EvenCircleSobolev.cosCoeffCLM 4 m
      (EvenCircleSobolev.cosMode 4 j * EvenCircleSobolev.cosMode 4 l) =
      (if m = ((j : ℤ) - l).natAbs then (1 / 2 : ℝ) else 0) +
        (if m = j + l then (1 / 2 : ℝ) else 0) := by
  rw [cosMode_mul_cosMode, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul,
    EvenCircleSobolev.cosCoeffCLM_cosMode, EvenCircleSobolev.cosCoeffCLM_cosMode]
  simp

private lemma cosCoeffCLM_cosMode_mul_cosMode_zero {j l m : ℕ}
    (h1 : m ≠ ((j : ℤ) - l).natAbs) (h2 : m ≠ j + l) :
    EvenCircleSobolev.cosCoeffCLM 4 m
      (EvenCircleSobolev.cosMode 4 j * EvenCircleSobolev.cosMode 4 l) = 0 := by
  rw [cosCoeffCLM_cosMode_mul_cosMode, ite_eq_right_iff.mpr fun h ↦ absurd h h1,
    ite_eq_right_iff.mpr fun h ↦ absurd h h2, add_zero]

/-- Vanishing of the quadratic mode-squared terms `termT1 K k a b` at `k = 1` and `k = K` when
`K ≥ 4`. -/
theorem termT1_ge_four {K : ℕ} (hK : 4 ≤ K) (k : ℕ) (hk : k = 1 ∨ k = K) (a b : ℝ) :
    termT1 K k a b = 0 := by
  change EvenCircleSobolev.cosCoeffCLM 4 k
    ((a • EvenCircleSobolev.cosMode 4 1 + b • EvenCircleSobolev.cosMode 4 K) ^ 2) = 0
  simp only [sq, add_mul, mul_add, smul_mul_smul_comm, map_add, map_smul, smul_eq_mul]
  rcases hk with rfl | rfl <;>
    (rw [cosCoeffCLM_cosMode_mul_cosMode_zero (by omega) (by omega),
      cosCoeffCLM_cosMode_mul_cosMode_zero (by omega) (by omega),
      cosCoeffCLM_cosMode_mul_cosMode_zero (by omega) (by omega),
      cosCoeffCLM_cosMode_mul_cosMode_zero (by omega) (by omega)]; ring)

private lemma ur2_1_ur200 {K : ℕ} (hK : 4 ≤ K) :
    EvenCircleSobolev.cosCoeffCLM 4 1 (EvenCircleSobolev.cosMode 4 1 * ur200 K (by omega)) =
      -(2 * baseSpeed K)⁻¹ - (4 * shiftedLinSymbol K 2)⁻¹ ∧
    EvenCircleSobolev.cosCoeffCLM 4 1 (EvenCircleSobolev.cosMode 4 K * ur200 K (by omega)) = 0 := by
  rw [ur200_ge_three (by omega)]
  simp only [mul_sub, mul_smul_comm, map_sub, map_smul, smul_eq_mul]
  refine ⟨?_, ?_⟩
  · rw [cosCoeffCLM_cosMode_mul_cosMode, cosCoeffCLM_cosMode_mul_cosMode]; norm_num; ring
  · rw [cosCoeffCLM_cosMode_mul_cosMode_zero (by omega) (by omega),
      cosCoeffCLM_cosMode_mul_cosMode_zero (by omega) (by omega)]; ring

private lemma ur2_1_ur110 {K : ℕ} (hK : 4 ≤ K) :
    EvenCircleSobolev.cosCoeffCLM 4 1 (EvenCircleSobolev.cosMode 4 1 * ur110 K (by omega)) = 0 ∧
    EvenCircleSobolev.cosCoeffCLM 4 1 (EvenCircleSobolev.cosMode 4 K * ur110 K (by omega)) =
      -((shiftedLinSymbol K ((K - 1 : ℕ) : ℤ))⁻¹ / 2 +
        (shiftedLinSymbol K ((K + 1 : ℕ) : ℤ))⁻¹ / 2) := by
  rw [ur110_ge_three (by omega)]
  have hKm1 : ((K - 1 : ℕ) : ℤ) = (K : ℤ) - 1 := by omega
  have hKp1 : ((K + 1 : ℕ) : ℤ) = (K : ℤ) + 1 := by omega
  simp only [mul_sub, mul_smul_comm, map_sub, map_smul, smul_eq_mul, ← hKm1, ← hKp1]
  refine ⟨?_, ?_⟩
  · rw [cosCoeffCLM_cosMode_mul_cosMode_zero (by omega) (by omega),
      cosCoeffCLM_cosMode_mul_cosMode_zero (by omega) (by omega)]; ring
  · rw [cosCoeffCLM_cosMode_mul_cosMode, cosCoeffCLM_cosMode_mul_cosMode]
    have ha : (1 : ℕ) = ((K : ℤ) - (K - 1 : ℕ)).natAbs := by omega
    have hb : (1 : ℕ) ≠ K + (K - 1) := by omega
    have hc : (1 : ℕ) = ((K : ℤ) - (K + 1 : ℕ)).natAbs := by omega
    have hd : (1 : ℕ) ≠ K + (K + 1) := by omega
    simp only [← ha, hb, ← hc, hd, ↓reduceIte]; ring

private lemma ur2_1_ur020 {K : ℕ} (hK : 4 ≤ K) :
    EvenCircleSobolev.cosCoeffCLM 4 1 (EvenCircleSobolev.cosMode 4 1 * ur020 K (by omega)) =
      -(2 * baseSpeed K)⁻¹ ∧
    EvenCircleSobolev.cosCoeffCLM 4 1 (EvenCircleSobolev.cosMode 4 K * ur020 K (by omega)) = 0 := by
  rw [ur020_ge_three (by omega)]
  have h2K : ((2 * K : ℕ) : ℤ) = 2 * (K : ℤ) := by push_cast; ring
  simp only [mul_sub, mul_smul_comm, map_sub, map_smul, smul_eq_mul, ← h2K]
  refine ⟨?_, ?_⟩
  · rw [cosCoeffCLM_cosMode_mul_cosMode,
      cosCoeffCLM_cosMode_mul_cosMode_zero (by omega) (by omega)]; norm_num
  · rw [cosCoeffCLM_cosMode_mul_cosMode_zero (by omega) (by omega),
      cosCoeffCLM_cosMode_mul_cosMode_zero (by omega) (by omega)]; ring

/-- Explicit cubic contribution of `ur2Quad` to the first-mode interaction term at `k = 1` for
`K ≥ 4`. -/
theorem termT2_ur2Quad_ge_four_one {K : ℕ} (hK : 4 ≤ K) (a b : ℝ) :
    EvenCircleSobolev.cosCoeffCLM 4 1 ((2 : ℝ) •
      ((a • EvenCircleSobolev.cosMode 4 1 + b • EvenCircleSobolev.cosMode 4 K) *
        ur2Quad K (by omega) a b)) =
      v300 K * a ^ 3 + w210 K * a * b ^ 2 := by
  rw [ur2Quad_eq]
  simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, map_add, map_smul, smul_eq_mul,
    (ur2_1_ur200 hK).1, (ur2_1_ur200 hK).2, (ur2_1_ur110 hK).1, (ur2_1_ur110 hK).2,
    (ur2_1_ur020 hK).1, (ur2_1_ur020 hK).2]
  rw [← sym_inv_expr_v300 hK, ← sym_inv_expr_w210 hK]; ring

private lemma ur2_K_ur200 {K : ℕ} (hK : 4 ≤ K) :
    EvenCircleSobolev.cosCoeffCLM 4 K (EvenCircleSobolev.cosMode 4 1 * ur200 K (by omega)) = 0 ∧
    EvenCircleSobolev.cosCoeffCLM 4 K (EvenCircleSobolev.cosMode 4 K * ur200 K (by omega)) =
      -(2 * baseSpeed K)⁻¹ := by
  rw [ur200_ge_three (by omega)]
  simp only [mul_sub, mul_smul_comm, map_sub, map_smul, smul_eq_mul]
  refine ⟨?_, ?_⟩
  · rw [cosCoeffCLM_cosMode_mul_cosMode_zero (by omega) (by omega),
      cosCoeffCLM_cosMode_mul_cosMode_zero (by omega) (by omega)]; ring
  · rw [cosCoeffCLM_cosMode_mul_cosMode, cosCoeffCLM_cosMode_mul_cosMode_zero (by omega) (by omega)]
    have ha : K = ((K : ℤ) - (0 : ℕ)).natAbs := by omega
    have hb : K = K + 0 := rfl
    simp only [← ha, ← hb, ↓reduceIte]; ring

private lemma ur2_K_ur110 {K : ℕ} (hK : 4 ≤ K) :
    EvenCircleSobolev.cosCoeffCLM 4 K (EvenCircleSobolev.cosMode 4 1 * ur110 K (by omega)) =
      -((shiftedLinSymbol K ((K - 1 : ℕ) : ℤ))⁻¹ / 2 +
        (shiftedLinSymbol K ((K + 1 : ℕ) : ℤ))⁻¹ / 2) ∧
    EvenCircleSobolev.cosCoeffCLM 4 K (EvenCircleSobolev.cosMode 4 K * ur110 K (by omega)) = 0 := by
  rw [ur110_ge_three (by omega)]
  have hKm1 : ((K - 1 : ℕ) : ℤ) = (K : ℤ) - 1 := by omega
  have hKp1 : ((K + 1 : ℕ) : ℤ) = (K : ℤ) + 1 := by omega
  simp only [mul_sub, mul_smul_comm, map_sub, map_smul, smul_eq_mul, ← hKm1, ← hKp1]
  refine ⟨?_, ?_⟩
  · have hsub1 : ((1 : ℕ) : ℤ) - ((K - 1 : ℕ) : ℤ) = -((K - 2 : ℕ) : ℤ) := by omega
    have hsub2 : ((1 : ℕ) : ℤ) - ((K + 1 : ℕ) : ℤ) = -((K : ℕ) : ℤ) := by omega
    have hk1 : K ≠ K - 2 := by omega
    have hk2 : K = 1 + (K - 1) := by omega
    have hk3 : K ≠ 1 + (K + 1) := by omega
    have hc1 : EvenCircleSobolev.cosCoeffCLM 4 K
        (EvenCircleSobolev.cosMode 4 1 * EvenCircleSobolev.cosMode 4 (K - 1)) = 1 / 2 := by
      rw [cosCoeffCLM_cosMode_mul_cosMode, hsub1, Int.natAbs_neg, Int.natAbs_natCast,
        ite_eq_right_iff.mpr (fun h ↦ absurd h hk1),
        ite_eq_left_iff.mpr (fun h ↦ absurd hk2 h), zero_add]
    have hc2 : EvenCircleSobolev.cosCoeffCLM 4 K
        (EvenCircleSobolev.cosMode 4 1 * EvenCircleSobolev.cosMode 4 (K + 1)) = 1 / 2 := by
      rw [cosCoeffCLM_cosMode_mul_cosMode, hsub2, Int.natAbs_neg, Int.natAbs_natCast,
        ite_eq_left_iff.mpr (fun h ↦ absurd rfl h),
        ite_eq_right_iff.mpr (fun h ↦ absurd h hk3), add_zero]
    rw [hc1, hc2]; ring
  · rw [cosCoeffCLM_cosMode_mul_cosMode_zero (by omega) (by omega),
      cosCoeffCLM_cosMode_mul_cosMode_zero (by omega) (by omega)]; ring

private lemma ur2_K_ur020 {K : ℕ} (hK : 4 ≤ K) :
    EvenCircleSobolev.cosCoeffCLM 4 K (EvenCircleSobolev.cosMode 4 1 * ur020 K (by omega)) = 0 ∧
    EvenCircleSobolev.cosCoeffCLM 4 K (EvenCircleSobolev.cosMode 4 K * ur020 K (by omega)) =
      -(2 * baseSpeed K)⁻¹ - (4 * shiftedLinSymbol K ((2 * K : ℕ) : ℤ))⁻¹ := by
  rw [ur020_ge_three (by omega)]
  have h2K : ((2 * K : ℕ) : ℤ) = 2 * (K : ℤ) := by push_cast; ring
  simp only [mul_sub, mul_smul_comm, map_sub, map_smul, smul_eq_mul, ← h2K]
  refine ⟨?_, ?_⟩
  · rw [cosCoeffCLM_cosMode_mul_cosMode_zero (by omega) (by omega),
      cosCoeffCLM_cosMode_mul_cosMode_zero (by omega) (by omega)]; ring
  · rw [cosCoeffCLM_cosMode_mul_cosMode, cosCoeffCLM_cosMode_mul_cosMode]
    have ha : K = ((K : ℤ) - (0 : ℕ)).natAbs := by omega
    have hb : K = K + 0 := rfl
    have hc : K = ((K : ℤ) - (2 * K : ℕ)).natAbs := by omega
    have hd : K ≠ K + 2 * K := by omega
    simp only [← ha, ← hb, ← hc, hd, ↓reduceIte]; ring

/-- Explicit cubic contribution of `ur2Quad` to the resonant-mode interaction term at `k = K` for
`K ≥ 4`. -/
theorem termT2_ur2Quad_ge_four_K {K : ℕ} (hK : 4 ≤ K) (a b : ℝ) :
    EvenCircleSobolev.cosCoeffCLM 4 K ((2 : ℝ) •
      ((a • EvenCircleSobolev.cosMode 4 1 + b • EvenCircleSobolev.cosMode 4 K) *
        ur2Quad K (by omega) a b)) =
      w210 K * a ^ 2 * b + w030 K * b ^ 3 := by
  rw [ur2Quad_eq]
  simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, map_add, map_smul, smul_eq_mul,
    (ur2_K_ur200 hK).1, (ur2_K_ur200 hK).2, (ur2_K_ur110 hK).1, (ur2_K_ur110 hK).2,
    (ur2_K_ur020 hK).1, (ur2_K_ur020 hK).2]
  rw [← sym_inv_expr_w210 hK, ← sym_inv_expr_w030 hK]; ring

/-- Quartic remainder bound for the cubic Taylor approximation of `tildeB K` near `(0, 0, 0)` when
`K ≥ 4`. -/
theorem isBigO_tildeB_ge_four_sub {K : ℕ} (hK : 4 ≤ K) :
    (fun p : ℝ × ℝ × ℝ ↦ tildeB K (by omega) p -
      (p.1 * p.2.2 + v300 K * p.1 ^ 3 + w210 K * p.1 * p.2.1 ^ 2,
        p.2.1 * p.2.2 + w210 K * p.1 ^ 2 * p.2.1 + w030 K * p.2.1 ^ 3)) =O[𝓝 (0 : ℝ × ℝ × ℝ)]
      (fun p ↦ ‖p‖ ^ 4) := by
  have h1 : (fun p : ℝ × ℝ × ℝ ↦ (tildeB K (by omega) p).1 -
      (p.1 * p.2.2 + v300 K * p.1 ^ 3 + w210 K * p.1 * p.2.1 ^ 2)) =
      fun p ↦ (termT2 K (by omega) 1 p -
        EvenCircleSobolev.cosCoeffCLM 4 1 ((2 : ℝ) •
          ((p.1 • EvenCircleSobolev.cosMode 4 1 + p.2.1 • EvenCircleSobolev.cosMode 4 K) *
            ur2Quad K (by omega) p.1 p.2.1))) + termT3 K (by omega) 1 p := by
    ext p; rw [tildeB_fst_eq, termT1_ge_four hK 1 (Or.inl rfl), termT2_ur2Quad_ge_four_one hK]; ring
  have h2 : (fun p : ℝ × ℝ × ℝ ↦ (tildeB K (by omega) p).2 -
      (p.2.1 * p.2.2 + w210 K * p.1 ^ 2 * p.2.1 + w030 K * p.2.1 ^ 3)) =
      fun p ↦ (termT2 K (by omega) K p -
        EvenCircleSobolev.cosCoeffCLM 4 K ((2 : ℝ) •
          ((p.1 • EvenCircleSobolev.cosMode 4 1 + p.2.1 • EvenCircleSobolev.cosMode 4 K) *
            ur2Quad K (by omega) p.1 p.2.1))) + termT3 K (by omega) K p := by
    ext p; rw [tildeB_snd_eq, termT1_ge_four hK K (Or.inr rfl), termT2_ur2Quad_ge_four_K hK]; ring
  have ho1 : (fun p : ℝ × ℝ × ℝ ↦ (tildeB K (by omega) p).1 -
      (p.1 * p.2.2 + v300 K * p.1 ^ 3 + w210 K * p.1 * p.2.1 ^ 2)) =O[𝓝 0]
      (fun p ↦ ‖p‖ ^ 4) := by
    rw [h1]; exact (isBigO_termT2_sub_ur2Quad K (by omega) 1).add (isBigO_termT3 K (by omega) 1)
  have ho2 : (fun p : ℝ × ℝ × ℝ ↦ (tildeB K (by omega) p).2 -
      (p.2.1 * p.2.2 + w210 K * p.1 ^ 2 * p.2.1 + w030 K * p.2.1 ^ 3)) =O[𝓝 0]
      (fun p ↦ ‖p‖ ^ 4) := by
    rw [h2]; exact (isBigO_termT2_sub_ur2Quad K (by omega) K).add (isBigO_termT3 K (by omega) K)
  exact ho1.prod_left ho2

end ExpansionHighK

/-! ### 2. Rescaled Bifurcation Map and Analytic Branch for `K ≥ 4` -/

section BranchHighK

/-- Rescaling map `(a, (\tilde{b}, \tilde{c}_r)) \mapsto (a, a\tilde{b}, a^2\tilde{c}_r)` for the
`K ≥ 4` bifurcation regime. -/
@[expose] def rescaleK (a : ℝ) (y : ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (a, a * y.1, a ^ 2 * y.2)

/-- Definitional unfolding of `rescaleK`. -/
theorem rescaleK_def (a : ℝ) (y : ℝ × ℝ) :
    rescaleK a y = (a, a * y.1, a ^ 2 * y.2) := rfl

/-- Rescaled bifurcation map $\tilde{\tilde{\mathcal{B}}}$ for `K ≥ 4`, defined via
`Bifurcation.dividedPow 3`. -/
@[expose] def tildeTildeBK (K : ℕ) (hK : 4 ≤ K) (q : ℝ × ℝ × ℝ) : ℝ × ℝ :=
  Bifurcation.dividedPow 3 (fun r : ℝ × (ℝ × ℝ) ↦ tildeB K (by omega) (rescaleK r.1 r.2))
    (q.1, (q.2.1, q.2.2))

/-- Definitional unfolding of `tildeTildeBK`. -/
theorem tildeTildeBK_def (K : ℕ) (hK : 4 ≤ K) (q : ℝ × ℝ × ℝ) :
    tildeTildeBK K hK q =
      Bifurcation.dividedPow 3 (fun r : ℝ × (ℝ × ℝ) ↦ tildeB K (by omega) (rescaleK r.1 r.2))
        (q.1, (q.2.1, q.2.2)) := rfl

/-- Leading polynomial limit map $P_K$ at $a = 0$ for the rescaled `K ≥ 4` bifurcation
equations. -/
@[expose] def limitPK (K : ℕ) (y : ℝ × ℝ) : ℝ × ℝ :=
  (v300 K + y.2 + w210 K * y.1 ^ 2, w210 K * y.1 + y.2 * y.1 + w030 K * y.1 ^ 3)

/-- Definitional unfolding of `limitPK`. -/
theorem limitPK_def (K : ℕ) (y : ℝ × ℝ) :
    limitPK K y =
      (v300 K + y.2 + w210 K * y.1 ^ 2, w210 K * y.1 + y.2 * y.1 + w030 K * y.1 ^ 3) := rfl

/-- Uniqueness of the real root `(0, -v300 K)` of `limitPK K y = 0` when `K ≥ 4`. -/
theorem limitPK_real_roots_eq {K : ℕ} (hK : 4 ≤ K) (y : ℝ × ℝ) :
    limitPK K y = 0 ↔ y = (0, -v300 K) := by
  constructor
  · intro h
    rw [Prod.ext_iff] at h
    have h1 : y.2 = -v300 K - w210 K * y.1 ^ 2 := by
      have hf := h.1; simp only [limitPK, Prod.fst_zero] at hf; linarith
    have h2 : (w030 K - w210 K) * y.1 ^ 3 - (v300 K - w210 K) * y.1 = 0 := by
      have hs := h.2; simp only [limitPK, Prod.snd_zero] at hs; rw [h1] at hs; linarith
    have hfac : y.1 * ((w030 K - w210 K) * y.1 ^ 2 - (v300 K - w210 K)) = 0 := by linarith
    have hy1 : y.1 = 0 := by
      rcases mul_eq_zero.mp hfac with h0 | hquad
      · exact h0
      · exfalso
        nlinarith [w030_sub_w210_neg hK, v300_sub_w210_pos hK, sq_nonneg y.1]
    rw [hy1, zero_pow two_ne_zero, mul_zero, sub_zero] at h1
    exact Prod.ext hy1 h1
  · rintro rfl
    ext <;> simp [limitPK]

private lemma hasFDerivAt_limitPK (K : ℕ) (y : ℝ × ℝ) :
    HasFDerivAt (limitPK K)
      ({ toFun := fun d : ℝ × ℝ ↦
          ((2 * w210 K * y.1) * d.1 + d.2,
            (w210 K + y.2 + 3 * w030 K * y.1 ^ 2) * d.1 + y.1 * d.2)
         map_add' := fun _ _ ↦ by ext <;> simp <;> ring
         map_smul' := fun r d ↦ by
           ext <;> simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, RingHom.id_apply] <;> ring
         cont := by fun_prop } : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) y := by
  have hfst : HasFDerivAt (fun z : ℝ × ℝ ↦ z.1) (ContinuousLinearMap.fst ℝ ℝ ℝ) y :=
    hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := y)
  have hsnd : HasFDerivAt (fun z : ℝ × ℝ ↦ z.2) (ContinuousLinearMap.snd ℝ ℝ ℝ) y :=
    hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := y)
  have hfst_sq : HasFDerivAt (fun z : ℝ × ℝ ↦ z.1 ^ 2)
      ((y.1 + y.1) • ContinuousLinearMap.fst ℝ ℝ ℝ) y := by
    simpa [sq, add_smul] using hfst.fun_mul hfst
  have hfst_cub : HasFDerivAt (fun z : ℝ × ℝ ↦ z.1 ^ 3)
      ((3 * y.1 ^ 2) • ContinuousLinearMap.fst ℝ ℝ ℝ) y := by
    have hmul := hfst_sq.fun_mul hfst
    refine (hmul.congr_of_eventuallyEq (Eventually.of_forall fun z ↦ by ring)).congr_fderiv
      (ContinuousLinearMap.ext fun d ↦ ?_)
    simp; ring
  have h1 : HasFDerivAt (fun z : ℝ × ℝ ↦ v300 K + z.2 + w210 K * z.1 ^ 2)
      (ContinuousLinearMap.snd ℝ ℝ ℝ +
        w210 K • ((y.1 + y.1) • ContinuousLinearMap.fst ℝ ℝ ℝ)) y := by
    simpa using ((hasFDerivAt_const (v300 K) y).fun_add hsnd).fun_add
      (hfst_sq.const_mul (w210 K))
  have h2 : HasFDerivAt
      (fun z : ℝ × ℝ ↦ w210 K * z.1 + z.2 * z.1 + w030 K * z.1 ^ 3)
      (w210 K • ContinuousLinearMap.fst ℝ ℝ ℝ +
        (y.2 • ContinuousLinearMap.fst ℝ ℝ ℝ + y.1 • ContinuousLinearMap.snd ℝ ℝ ℝ) +
        w030 K • ((3 * y.1 ^ 2) • ContinuousLinearMap.fst ℝ ℝ ℝ)) y := by
    simpa using ((hfst.const_mul (w210 K)).fun_add (hsnd.fun_mul hfst)).fun_add
      (hfst_cub.const_mul (w030 K))
  refine (h1.prodMk h2).congr_fderiv (ContinuousLinearMap.ext fun d ↦ Prod.ext ?_ ?_)
  · simp; ring
  · simp; ring

private lemma tildeTildeBK_bridge {K : ℕ} (hK : 4 ≤ K) (y₀ : ℝ × ℝ) :
    AnalyticAt ℝ (fun r : ℝ × (ℝ × ℝ) ↦ tildeTildeBK K hK (r.1, r.2.1, r.2.2)) ((0 : ℝ), y₀) ∧
      (∀ᶠ r : ℝ × (ℝ × ℝ) in 𝓝 ((0 : ℝ), y₀),
        r.1 ^ 3 • tildeTildeBK K hK (r.1, r.2.1, r.2.2) = tildeB K (by omega) (rescaleK r.1 r.2)) ∧
      tildeTildeBK K hK (0, y₀.1, y₀.2) = limitPK K y₀ ∧
      fderiv ℝ (fun y : ℝ × ℝ ↦ tildeTildeBK K hK (0, y.1, y.2)) y₀ = fderiv ℝ (limitPK K) y₀ := by
  let h : ℝ × (ℝ × ℝ) → ℝ × ℝ := fun r ↦ tildeB K (by omega) (rescaleK r.1 r.2)
  have hh : AnalyticAt ℝ h ((0 : ℝ), y₀) := by
    have hr0 : rescaleK 0 y₀ ∈ auxOpen K (by omega) := by
      simpa [rescaleK] using zero_mem_auxOpen K (by omega)
    have hres_an : AnalyticAt ℝ (fun r : ℝ × (ℝ × ℝ) ↦ rescaleK r.1 r.2) ((0 : ℝ), y₀) :=
      analyticAt_fst.prod ((analyticAt_fst.mul (analyticAt_fst.comp analyticAt_snd)).prod
        ((analyticAt_fst.pow 2).mul (analyticAt_snd.comp analyticAt_snd)))
    exact (analyticOnNhd_tildeB K (by omega) _ hr0).comp_of_eq hres_an rfl
  have hrem : ∀ᶠ y : ℝ × ℝ in 𝓝 y₀,
      (fun a : ℝ ↦ h (a, y) - a ^ 3 • limitPK K y) =O[𝓝 (0 : ℝ)] (fun a : ℝ ↦ a ^ 4) := by
    refine Eventually.of_forall fun y ↦ ?_
    have h4 := isBigO_comp_rescale_norm4 (c₁ := 1) (c₂ := 1) (d := 2) (by norm_num)
      (isBigO_tildeB_ge_four_sub hK) y
    have hdiff_id : (fun a : ℝ ↦ h (a, y) - a ^ 3 • limitPK K y) =
        fun a ↦ tildeB K (by omega) (a, 1 * a * y.1, 1 * a ^ 2 * y.2) -
          (a * (1 * a ^ 2 * y.2) + v300 K * a ^ 3 + w210 K * a * (1 * a * y.1) ^ 2,
            (1 * a * y.1) * (1 * a ^ 2 * y.2) + w210 K * a ^ 2 * (1 * a * y.1) +
              w030 K * (1 * a * y.1) ^ 3) := by
      ext a <;> simp [h, rescaleK, limitPK] <;> ring
    rwa [← hdiff_id] at h4
  have hdiv := dividedPow_analytic_of_sub_isBigO 3 hh hrem
  have heq : Bifurcation.dividedPow 3 h =
      fun r : ℝ × (ℝ × ℝ) ↦ tildeTildeBK K hK (r.1, r.2.1, r.2.2) :=
    funext fun r ↦ by dsimp only [tildeTildeBK, h]
  refine ⟨heq ▸ hdiv.1, ?_, (congrFun heq (0, y₀)).symm.trans hdiv.2.2.1, ?_⟩
  · filter_upwards [hdiv.2.1] with r hr
    exact (congrArg (r.1 ^ 3 • ·) (congrFun heq r)).symm.trans hr
  · exact (congrArg (fun F : ℝ × (ℝ × ℝ) → ℝ × ℝ ↦ fderiv ℝ (fun y : ℝ × ℝ ↦ F (0, y)) y₀)
      heq).symm.trans hdiv.2.2.2

private lemma exists_kHighBranch_raw {K : ℕ} (hK : 4 ≤ K) :
    ∃ (b_t c_t : ℝ → ℝ),
      AnalyticAt ℝ b_t 0 ∧ AnalyticAt ℝ c_t 0 ∧ b_t 0 = 0 ∧ c_t 0 = -v300 K ∧
      (∀ᶠ a : ℝ in 𝓝 0, tildeTildeBK K hK (a, b_t a, c_t a) = 0) ∧
      (∀ᶠ q : ℝ × ℝ × ℝ in 𝓝 (0, 0, -v300 K),
        tildeTildeBK K hK q = 0 ↔ b_t q.1 = q.2.1 ∧ c_t q.1 = q.2.2) := by
  let y₀ : ℝ × ℝ := (0, -v300 K)
  obtain ⟨hh, _, hval, hder⟩ := tildeTildeBK_bridge hK y₀
  have hh0 : tildeTildeBK K hK (0, y₀.1, y₀.2) = 0 := by rw [hval, limitPK_real_roots_eq hK]
  have hP : ∀ x : ℝ × ℝ, fderiv ℝ (limitPK K) y₀ x =
      (0 * x.1 + 1 * x.2, (w210 K - v300 K) * x.1 + 0 * x.2) := fun x ↦ by
    rw [(hasFDerivAt_limitPK K y₀).fderiv]
    refine Prod.ext ?_ ?_ <;> (dsimp [y₀]; ring)
  have hdet : (0 : ℝ) * 0 - 1 * (w210 K - v300 K) ≠ 0 := by linarith [v300_sub_w210_pos hK]
  exact analytic_implicit_pair_exists hh hh0 (isInvertible_inr_comp_fderiv hh hder hP hdet)

/-- Rescaled amplitude ratio $\tilde{b}(a)$ along the local real-analytic Wilton ripple branch for
`K ≥ 4`. -/
def kHighBranchB (K : ℕ) (hK : 4 ≤ K) : ℝ → ℝ := (exists_kHighBranch_raw hK).choose

/-- Rescaled wave-speed correction $\tilde{c}_r(a)$ along the local real-analytic Wilton ripple
branch for `K ≥ 4`. -/
def kHighBranchCr (K : ℕ) (hK : 4 ≤ K) : ℝ → ℝ :=
  (exists_kHighBranch_raw hK).choose_spec.choose

private lemma kHighBranch_spec {K : ℕ} (hK : 4 ≤ K) :
    AnalyticAt ℝ (kHighBranchB K hK) 0 ∧ AnalyticAt ℝ (kHighBranchCr K hK) 0 ∧
      kHighBranchB K hK 0 = 0 ∧ kHighBranchCr K hK 0 = -v300 K ∧
      (∀ᶠ a : ℝ in 𝓝 0, tildeTildeBK K hK (a, kHighBranchB K hK a, kHighBranchCr K hK a) = 0) ∧
      (∀ᶠ q : ℝ × ℝ × ℝ in 𝓝 (0, 0, -v300 K),
        tildeTildeBK K hK q = 0 ↔ kHighBranchB K hK q.1 = q.2.1 ∧ kHighBranchCr K hK q.1 = q.2.2) :=
  (exists_kHighBranch_raw hK).choose_spec.choose_spec

/-- Real-analyticity of `kHighBranchB K hK` and `kHighBranchCr K hK` at `a = 0` for `K ≥ 4`. -/
theorem kHighBranch_analyticAt {K : ℕ} (hK : 4 ≤ K) :
    AnalyticAt ℝ (kHighBranchB K hK) 0 ∧ AnalyticAt ℝ (kHighBranchCr K hK) 0 :=
  ⟨(kHighBranch_spec hK).1, (kHighBranch_spec hK).2.1⟩

/-- Base values `kHighBranchB K hK 0 = 0` and `kHighBranchCr K hK 0 = -v300 K` at `a = 0`. -/
theorem kHighBranch_zero {K : ℕ} (hK : 4 ≤ K) :
    kHighBranchB K hK 0 = 0 ∧ kHighBranchCr K hK 0 = -v300 K :=
  ⟨(kHighBranch_spec hK).2.2.1, (kHighBranch_spec hK).2.2.2.1⟩

/-- Local equivalence between `tildeTildeBK K hK q = 0` and the graph of
`(kHighBranchB K hK, kHighBranchCr K hK)` near `(0, 0, -v300 K)`. -/
theorem kHighBranch_local_unique {K : ℕ} (hK : 4 ≤ K) :
    ∀ᶠ q : ℝ × ℝ × ℝ in 𝓝 (0, 0, -v300 K),
      tildeTildeBK K hK q = 0 ↔
        kHighBranchB K hK q.1 = q.2.1 ∧ kHighBranchCr K hK q.1 = q.2.2 :=
  (kHighBranch_spec hK).2.2.2.2.2

/-- Constructed $1 : K$ Wilton ripple profile in `EvenCircleSobolev 4` for `K ≥ 4`. -/
@[expose] def uKHigh (K : ℕ) (hK : 4 ≤ K) (a : ℝ) : EvenCircleSobolev 4 :=
  a • EvenCircleSobolev.cosMode 4 1 + (a * kHighBranchB K hK a) • EvenCircleSobolev.cosMode 4 K +
    ur K (by omega) (a, a * kHighBranchB K hK a, a ^ 2 * kHighBranchCr K hK a)

/-- Definitional unfolding of `uKHigh`. -/
theorem uKHigh_def (K : ℕ) (hK : 4 ≤ K) (a : ℝ) :
    uKHigh K hK a =
      a • EvenCircleSobolev.cosMode 4 1 +
        (a * kHighBranchB K hK a) • EvenCircleSobolev.cosMode 4 K +
        ur K (by omega) (a, a * kHighBranchB K hK a, a ^ 2 * kHighBranchCr K hK a) := rfl

/-- Constructed $1 : K$ Wilton ripple wave speed `baseSpeed K + a ^ 2 * kHighBranchCr K hK a` for
`K ≥ 4`. -/
@[expose] def cKHigh (K : ℕ) (hK : 4 ≤ K) (a : ℝ) : ℝ :=
  baseSpeed K + a ^ 2 * kHighBranchCr K hK a

/-- Definitional unfolding of `cKHigh`. -/
theorem cKHigh_def (K : ℕ) (hK : 4 ≤ K) (a : ℝ) :
    cKHigh K hK a = baseSpeed K + a ^ 2 * kHighBranchCr K hK a := rfl

/-- Locally near `a = 0`, `(cKHigh K hK a, uKHigh K hK a)` solves `kawaharaOp K = 0`, has a
$C^\infty$ real-valued periodic representative, and lifts to `EvenCircleSobolev 6`. -/
theorem kHighBranch_solves_kawaharaOp {K : ℕ} (hK : 4 ≤ K) :
    ∀ᶠ a : ℝ in 𝓝 (0 : ℝ),
      kawaharaOp K (cKHigh K hK a, uKHigh K hK a) = 0 ∧
      ContDiff ℝ ∞ (fun x : ℝ ↦
        EvenCircleSobolev.toRealContinuousMap (2 * π) (by norm_num) (uKHigh K hK a) x) ∧
      (∃ v : EvenCircleSobolev 6, EvenCircleSobolev.inclusion (by norm_num) v = uKHigh K hK a) := by
  let y₀ : ℝ × ℝ := (0, -v300 K)
  have hbridge := (tildeTildeBK_bridge hK y₀).2.1
  have hcont_b : ContinuousAt (kHighBranchB K hK) 0 := (kHighBranch_analyticAt hK).1.continuousAt
  have hcont_c : ContinuousAt (kHighBranchCr K hK) 0 := (kHighBranch_analyticAt hK).2.continuousAt
  have hcont_pair : ContinuousAt (fun a : ℝ ↦ (a, (kHighBranchB K hK a, kHighBranchCr K hK a))) 0 :=
    continuousAt_id.prodMk (hcont_b.prodMk hcont_c)
  have hzero_pair : ((0 : ℝ), (kHighBranchB K hK 0, kHighBranchCr K hK 0)) = (0, y₀) := by
    simp [y₀, (kHighBranch_zero hK).1, (kHighBranch_zero hK).2]
  have hev_fac : ∀ᶠ a : ℝ in 𝓝 0,
      a ^ 3 • tildeTildeBK K hK (a, kHighBranchB K hK a, kHighBranchCr K hK a) =
        tildeB K (by omega) (rescaleK a (kHighBranchB K hK a, kHighBranchCr K hK a)) :=
    hcont_pair.tendsto.eventually (hzero_pair ▸ hbridge)
  let p : ℝ → ℝ × ℝ × ℝ := fun a ↦ (a, a * kHighBranchB K hK a, a ^ 2 * kHighBranchCr K hK a)
  have hp_cont : ContinuousAt p 0 :=
    continuousAt_id.prodMk ((continuousAt_id.mul hcont_b).prodMk
      ((continuousAt_id.pow 2).mul hcont_c))
  have hp0 : p 0 = (0, 0, 0) := by simp [p]
  have hp_open : ∀ᶠ a : ℝ in 𝓝 0, p a ∈ auxOpen K (by omega) :=
    hp_cont.tendsto.eventually (hp0 ▸ auxOpen_mem_nhds K (by omega))
  filter_upwards [(kHighBranch_spec hK).2.2.2.2.1, hev_fac, hp_open] with a htilde0 hfac hp_mem
  have hres_eq : rescaleK a (kHighBranchB K hK a, kHighBranchCr K hK a) = p a := rfl
  have htildeB0 : tildeB K (by omega) (p a) = 0 := by
    rw [← hres_eq, ← hfac, htilde0, smul_zero]
  have hkop : kawaharaOp K (cKHigh K hK a, uKHigh K hK a) = 0 := by
    have hpair := (kawaharaOp_eq_zero_iff_urAux K (by omega) hp_mem
      (urAux_mem_auxValOpen K (by omega) hp_mem)).mpr ⟨rfl, htildeB0⟩
    simpa [cKHigh_def, uKHigh_def, p, add_assoc] using hpair
  refine ⟨hkop, contDiff_toRealContinuousMap_of_kawaharaOp_eq_zero K hkop, ?_⟩
  obtain ⟨v, hv⟩ := exists_evenCircleSobolev_of_kawaharaOp_eq_zero K hkop 1
  exact ⟨EvenCircleSobolev.inclusion (by norm_num) v,
    EvenCircleSobolev.ext_realCoeff fun n ↦ by
      simpa using congrArg (fun x : EvenCircleSobolev 4 ↦ x.realCoeff n) hv⟩

end BranchHighK

end Papers.arxiv_2411_13508

end
