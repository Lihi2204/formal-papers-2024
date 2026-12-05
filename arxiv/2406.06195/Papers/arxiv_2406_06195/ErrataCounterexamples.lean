module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: B. A. Omirov, Sh. B. Redjepov, J. B.
   Usmonov, "2D Moore CA with new boundary conditions and its reversibility", arXiv:2406.06195,
   https://arxiv.org/abs/2406.06195. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Data.ZMod.Basic
public import Papers.arxiv_2406_06195.Reversibility

import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.FinCases

/-!
# Concrete Counterexamples for Source Discrepancies in `arXiv:2406.06195`

This module formalizes concrete counterexamples—satisfying all standing assumptions of Omirov,
Redjepov, and Usmonov (`ZMod p` for prime `p ≥ 3`, grid dimensions `m, n ≥ 3`, and nonzero local
rule weights)—witnessing each of the five errata groups in
`Aritcle.tex`:

1. **Theorem `\label{thm20}` (`T_R^λ` and `T_R^σ`, lines 627, 672–711)**: on a `3 × 3` grid over
   `ZMod 5` with uniform nonzero weights `⟨1, 1, 1, 1, 1, 1, 1, 1⟩`, the source block formulas
   `paperLambdaRuleMatrix` and `paperSigmaRuleMatrix` disagree with `ruleMatrix 3 3 lambdaBC` and
   `ruleMatrix 3 3 sigmaBC`.
2. **Proposition `\label{detprop}` and Section 5 `B_1` Cases 3–4 (lines 978–980, 1212–1214)**: on
   `3 × 3` blocks over `ZMod 5` arising from fully nonzero Moore rules, both `det(A_1 - I)` and
   `det(B_1)` disagree with the printed formulas in Cases 3 and 4.
3. **Section 4 Fixed-Point Proposition Case 2 (line 991)**: on a `3 × 3` grid over `ZMod 3` with
   `b = 1, d = 2 = -1 ≠ 0, 1, f = 0, h = 0`, the configuration `(0, 0, 0; 0, 0, 0; 1, 2, 1)` is a
   nonzero fixed point of `T_R^φ`, so `Fix(T_R^φ) ≠ {0}`.
4. **Lemma `\label{lem1}`, Remark `\label{rem2}`, and `T_R^{φ_{90°}}` rank theorem (lines 1093,
   1174, 1224–1228)**: literal `paperLem1Seq` and `paperRem2Seq` fail on `3 × 3` block matrices
   over `ZMod 3`, and for `w = ⟨1, 1, 1, 1, 1, 1, 2, 1⟩` on a `3 × 3` grid over `ZMod 3`, both
   `blockC2` and `blockD2` are invertible while the constant-`C_2⁻¹` formula yields rank `8`
   instead of the true rank `9`.
5. **Example `\label{ex1}` (lines 1230–1319)**: on the `4 × 3` grid over `ZMod 3` with
   `ex1Rule`, the printed `paperEx1D1` misses the `(2, 1)` entry `1`, printed `paperEx1P4` has
   determinant `0` and rank `2` (giving apparent rank `11 ≠ 12`), whereas the true rule matrix has
   full rank `12` and is reversible with no Garden of Eden configurations.
-/

public section

namespace Papers.arxiv_2406_06195

open scoped Matrix

/-! ### Private matrix-computation helpers -/

section Helpers

private lemma mat3_rank_eq_two {K : Type*} [Field K] (A : Matrix (Fin 3) (Fin 3) K)
    (hdet0 : A.det = 0) (r c : Fin 2 → Fin 3) (hsub : (A.submatrix r c).det ≠ 0) :
    A.rank = 2 := by
  have hle3 : A.rank ≤ 3 := A.rank_le_height
  have hne3 : A.rank ≠ 3 := by
    intro h3
    have hsurj : A.mulVec.Surjective :=
      Matrix.mulVec_surjective_iff_rank_eq_card.mpr (h3.trans (Fintype.card_fin 3).symm)
    have hunit : IsUnit A := Matrix.mulVec_surjective_iff_isUnit.mp hsurj
    have hdetu : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det A).mp hunit
    exact (isUnit_iff_ne_zero.mp hdetu) hdet0
  have hge2 : 2 ≤ A.rank := by
    have hrsub : (A.submatrix r c).rank = 2 :=
      (Matrix.rank_of_det_ne_zero hsub).trans (Fintype.card_fin 2)
    exact hrsub ▸ Matrix.rank_submatrix_le A r c
  omega

private lemma inv_eq_of_mul_eq_one_mat3 {K : Type*} [CommRing K]
    (A B : Matrix (Fin 3) (Fin 3) K) (hdet : IsUnit A.det) (hmul : A * B = 1) :
    A⁻¹ = B := by
  calc
    A⁻¹ = A⁻¹ * 1 := (Matrix.mul_one _).symm
    _ = A⁻¹ * (A * B) := by rw [hmul]
    _ = (A⁻¹ * A) * B := (Matrix.mul_assoc _ _ _).symm
    _ = 1 * B := by rw [Matrix.nonsing_inv_mul _ hdet]
    _ = B := Matrix.one_mul B

private lemma mat3_rank_eq_three {K : Type*} [Field K] (A : Matrix (Fin 3) (Fin 3) K)
    (hdet : A.det ≠ 0) : A.rank = 3 :=
  (Matrix.rank_of_det_ne_zero hdet).trans (Fintype.card_fin 3)

end Helpers

/-! ### 1. Erratum 1: `T_R^λ` and `T_R^σ` in Theorem `\label{thm20}` -/

section Erratum1Thm20

/-- Uniform nonzero Moore rule over `ZMod 5` witnessing the `T_R^λ` and `T_R^σ` errata. -/
def thm20Rule : MooreRule (ZMod 5) := ⟨1, 1, 1, 1, 1, 1, 1, 1⟩

theorem thm20Rule_def : thm20Rule = ⟨1, 1, 1, 1, 1, 1, 1, 1⟩ := by rfl

/-- All 8 weights of `thm20Rule` are nonzero over `ZMod 5` (`5` prime, `3 ≤ 5`). -/
theorem thm20Rule_standing_assumptions :
    Nat.Prime 5 ∧ 3 ≤ 5 ∧
      thm20Rule.nw ≠ 0 ∧ thm20Rule.n ≠ 0 ∧ thm20Rule.ne ≠ 0 ∧ thm20Rule.e ≠ 0 ∧
      thm20Rule.se ≠ 0 ∧ thm20Rule.s ≠ 0 ∧ thm20Rule.sw ≠ 0 ∧ thm20Rule.w ≠ 0 := by
  rw [thm20Rule_def]
  decide

/-- At `(finProdFinEquiv (0, 2), finProdFinEquiv (1, 0))`, the true `ruleMatrix 3 3 lambdaBC` has
entry `1` (from `e = w.se`), whereas `paperLambdaRuleMatrix` has `0`. -/
theorem lambda_paper_entry_erp :
    ruleMatrix 3 3 lambdaBC thm20Rule (finProdFinEquiv (0, 2)) (finProdFinEquiv (1, 0)) = 1 ∧
      paperLambdaRuleMatrix thm20Rule 3 (by decide) 3
        (finProdFinEquiv (0, 2)) (finProdFinEquiv (1, 0)) = 0 := by
  rw [ruleMatrix_lambdaBC (by decide) (by decide), paperLambdaRuleMatrix_def,
    blockTridiagCorner_apply_prod, blockTridiagCorner_apply_prod,
    blockTridiagBlocks_zero_one (bi := (0 : Fin 3)) (bj := (1 : Fin 3))
      _ _ _ _ _ _ _ _ _ rfl rfl,
    blockTridiagBlocks_zero_one (bi := (0 : Fin 3)) (bj := (1 : Fin 3))
      _ _ _ _ _ _ _ _ _ rfl rfl,
    blockErp_apply, paperBlockErp_apply, thm20Rule_def]
  decide

/-- At `(finProdFinEquiv (0, 2), finProdFinEquiv (0, 1))`, the true `ruleMatrix 3 3 lambdaBC` has
entry `1`, whereas `paperLambdaRuleMatrix` has `2` (spurious `w.se` in `paperBlockFrp`). -/
theorem lambda_paper_entry_frp :
    ruleMatrix 3 3 lambdaBC thm20Rule (finProdFinEquiv (0, 2)) (finProdFinEquiv (0, 1)) = 1 ∧
      paperLambdaRuleMatrix thm20Rule 3 (by decide) 3
        (finProdFinEquiv (0, 2)) (finProdFinEquiv (0, 1)) = 2 := by
  rw [ruleMatrix_lambdaBC (by decide) (by decide), paperLambdaRuleMatrix_def,
    blockTridiagCorner_apply_prod, blockTridiagCorner_apply_prod,
    blockTridiagBlocks_zero_zero (bi := (0 : Fin 3)) (bj := (0 : Fin 3))
      _ _ _ _ _ _ _ _ _ rfl rfl,
    blockTridiagBlocks_zero_zero (bi := (0 : Fin 3)) (bj := (0 : Fin 3))
      _ _ _ _ _ _ _ _ _ rfl rfl,
    blockArp_apply, paperBlockFrp_apply, thm20Rule_def]
  decide

/-- Concrete `3 × 3` counterexample over `ZMod 5` showing `ruleMatrix 3 3 lambdaBC` disagrees
with the source display `paperLambdaRuleMatrix`. -/
theorem lambda_paper_counterexample :
    ruleMatrix 3 3 lambdaBC thm20Rule ≠ paperLambdaRuleMatrix thm20Rule 3 (by decide) 3 := by
  intro heq
  have h := congrFun₂ heq (finProdFinEquiv (0, 2)) (finProdFinEquiv (1, 0))
  obtain ⟨h1, h0⟩ := lambda_paper_entry_erp
  rw [h1, h0] at h
  exact absurd h (by decide)

/-- At the bottom-left corner `(finProdFinEquiv (2, 0), finProdFinEquiv (0, 0))`, the true
`ruleMatrix 3 3 sigmaBC` has entry `0`, whereas `paperSigmaRuleMatrix` places `blockDra` with
entry `2`. -/
theorem sigma_paper_entry :
    ruleMatrix 3 3 sigmaBC thm20Rule (finProdFinEquiv (2, 0)) (finProdFinEquiv (0, 0)) = 0 ∧
      paperSigmaRuleMatrix thm20Rule 3 (by decide) 3
        (finProdFinEquiv (2, 0)) (finProdFinEquiv (0, 0)) = 2 := by
  rw [ruleMatrix_sigmaBC (by decide) (by decide), paperSigmaRuleMatrix_def,
    blockTridiagCorner_apply_prod, blockTridiagCorner_apply_prod,
    blockTridiagBlocks_last_zero (bi := (2 : Fin 3)) (bj := (0 : Fin 3))
      _ _ _ _ _ _ _ _ _ (by decide) rfl rfl,
    blockTridiagBlocks_last_zero (bi := (2 : Fin 3)) (bj := (0 : Fin 3))
      _ _ _ _ _ _ _ _ _ (by decide) rfl rfl,
    Matrix.zero_apply, blockDra_apply, thm20Rule_def]
  decide

/-- Concrete `3 × 3` counterexample over `ZMod 5` showing `ruleMatrix 3 3 sigmaBC` disagrees with
the source display `paperSigmaRuleMatrix`. -/
theorem sigma_paper_counterexample :
    ruleMatrix 3 3 sigmaBC thm20Rule ≠ paperSigmaRuleMatrix thm20Rule 3 (by decide) 3 := by
  intro heq
  have h := congrFun₂ heq (finProdFinEquiv (2, 0)) (finProdFinEquiv (0, 0))
  obtain ⟨h0, h2⟩ := sigma_paper_entry
  rw [h0, h2] at h
  exact absurd h (by decide)

end Erratum1Thm20

/-! ### 2. Erratum 2: Proposition `\label{detprop}` and `B_1` Cases 3 & 4 -/

section Erratum2Determinants

local instance instFactPrimeFiveErrata : Fact (Nat.Prime 5) := ⟨by decide⟩

/-- Nonzero Moore rule over `ZMod 5` realizing `d = 1, h = 3` (`d + h = -1`, `d ≠ h`) for
`detprop` Case 3. -/
def detpropCase3Rule : MooreRule (ZMod 5) := ⟨1, 1, 1, 1, 1, 1, 1, 3⟩

theorem detpropCase3Rule_def : detpropCase3Rule = ⟨1, 1, 1, 1, 1, 1, 1, 3⟩ := by rfl

/-- Nonzero Moore rule over `ZMod 5` realizing `d = 2, h = 2` (`d + h = -1`, `d = h`) for
`detprop` Case 4. -/
def detpropCase4Rule : MooreRule (ZMod 5) := ⟨1, 1, 1, 2, 1, 1, 1, 2⟩

theorem detpropCase4Rule_def : detpropCase4Rule = ⟨1, 1, 1, 2, 1, 1, 1, 2⟩ := by rfl

/-- Nonzero Moore rule over `ZMod 5` realizing `e = 1, g = 2, f = 3 = e + g` (`e ≠ g`) for
`blockB1` Case 3. -/
def blockB1Case3Rule : MooreRule (ZMod 5) := ⟨1, 1, 1, 1, 1, 3, 2, 1⟩

theorem blockB1Case3Rule_def : blockB1Case3Rule = ⟨1, 1, 1, 1, 1, 3, 2, 1⟩ := by rfl

/-- Nonzero Moore rule over `ZMod 5` realizing `e = 1, g = 1, f = 2 = e + g` (`e = g`) for
`blockB1` Case 4. -/
def blockB1Case4Rule : MooreRule (ZMod 5) := ⟨1, 1, 1, 1, 1, 2, 1, 1⟩

theorem blockB1Case4Rule_def : blockB1Case4Rule = ⟨1, 1, 1, 1, 1, 2, 1, 1⟩ := by rfl

/-- Counterexample for `\label{detprop}` Case 3 (`n = 3`, `ZMod 5`, `d = 1`, `h = 3`):
`d * h ≠ 0`, `d + h = -1`, `d ≠ h`, true determinant is `1`, while the source formula gives
`4`. -/
theorem detprop_case3_counterexample :
    (1 : ZMod 5) * 3 ≠ 0 ∧ (1 : ZMod 5) + 3 = -1 ∧ (1 : ZMod 5) ≠ 3 ∧
      (reflexRightTridiag (3 : ZMod 5) (-1) 1 3).det = 1 ∧
      (((1 : ZMod 5) ^ 3 - 3 ^ 3) / (1 - 3)) * 3 = 4 ∧
      (reflexRightTridiag (3 : ZMod 5) (-1) 1 3).det ≠
        (((1 : ZMod 5) ^ 3 - 3 ^ 3) / (1 - 3)) * 3 := by
  have hdet : (reflexRightTridiag (3 : ZMod 5) (-1) 1 3).det = 1 := by
    rw [det_A1_sub_one_of_add_eq_neg_one (by decide : (1 : ZMod 5) + 3 = -1) (by decide : 1 ≤ 3)]
    decide
  have hinv : (1 - 3 : ZMod 5)⁻¹ = 2 :=
    ZMod.inv_eq_of_mul_eq_one 5 (1 - 3) 2 (by decide)
  have hpaper : (((1 : ZMod 5) ^ 3 - 3 ^ 3) / (1 - 3)) * 3 = 4 := by
    rw [div_eq_mul_inv, hinv]
    decide
  refine ⟨by decide, by decide, by decide, hdet, hpaper, ?_⟩
  rw [hdet, hpaper]
  decide

/-- Link showing `detprop_case3_counterexample` arises from `blockA1 detpropCase3Rule 3 - 1` with
all 8 rule weights nonzero. -/
theorem blockA1_detprop_case3_counterexample :
    (blockA1 detpropCase3Rule 3 (by decide) - 1).det ≠
      (((1 : ZMod 5) ^ 3 - 3 ^ 3) / (1 - 3)) * 3 := by
  rw [blockA1_sub_one_eq_reflexRightTridiag, detpropCase3Rule_def]
  exact detprop_case3_counterexample.2.2.2.2.2

/-- Counterexample for `\label{detprop}` Case 4 (`n = 3`, `ZMod 5`, `d = 2`, `h = 2`):
`d * h ≠ 0`, `d + h = -1`, `d = h`, true determinant is `1`, while the source formula gives
`4`. -/
theorem detprop_case4_counterexample :
    (2 : ZMod 5) * 2 ≠ 0 ∧ (2 : ZMod 5) + 2 = -1 ∧ (2 : ZMod 5) = 2 ∧
      (reflexRightTridiag (2 : ZMod 5) (-1) 2 3).det = 1 ∧
      (3 : ZMod 5) * 2 ^ 3 = 4 ∧
      (reflexRightTridiag (2 : ZMod 5) (-1) 2 3).det ≠ (3 : ZMod 5) * 2 ^ 3 := by
  have hdet : (reflexRightTridiag (2 : ZMod 5) (-1) 2 3).det = 1 := by
    rw [det_A1_sub_one_of_add_eq_neg_one_of_eq
      (by decide : (2 : ZMod 5) + 2 = -1) rfl (by decide : 1 ≤ 3)]
    decide
  have hpaper : (3 : ZMod 5) * 2 ^ 3 = 4 := by decide
  refine ⟨by decide, by decide, rfl, hdet, hpaper, ?_⟩
  rw [hdet, hpaper]
  decide

/-- Link showing `detprop_case4_counterexample` arises from `blockA1 detpropCase4Rule 3 - 1` with
all 8 rule weights nonzero. -/
theorem blockA1_detprop_case4_counterexample :
    (blockA1 detpropCase4Rule 3 (by decide) - 1).det ≠ (3 : ZMod 5) * 2 ^ 3 := by
  rw [blockA1_sub_one_eq_reflexRightTridiag, detpropCase4Rule_def]
  exact detprop_case4_counterexample.2.2.2.2.2

/-- Counterexample for `blockB1` Case 3 (`n = 3`, `ZMod 5`, `w = ⟨1, 1, 1, 1, 1, 3, 2, 1⟩`):
`e = 1, g = 2, f = 3 = e + g`, true determinant is `2`, while the source formula gives `4`. -/
theorem blockB1_case3_counterexample :
    blockB1Case3Rule.se * blockB1Case3Rule.sw ≠ 0 ∧
      blockB1Case3Rule.s = blockB1Case3Rule.se + blockB1Case3Rule.sw ∧
      blockB1Case3Rule.se ≠ blockB1Case3Rule.sw ∧
      (blockB1 blockB1Case3Rule 3 (by decide)).det = 2 ∧
      (((1 : ZMod 5) ^ 3 - 2 ^ 3) / (1 - 2)) * 2 = 4 ∧
      (blockB1 blockB1Case3Rule 3 (by decide)).det ≠
        (((1 : ZMod 5) ^ 3 - 2 ^ 3) / (1 - 2)) * 2 := by
  have hadd : blockB1Case3Rule.s = blockB1Case3Rule.se + blockB1Case3Rule.sw := by
    rw [blockB1Case3Rule_def]; decide
  have hdet : (blockB1 blockB1Case3Rule 3 (by decide)).det = 2 := by
    rw [det_blockB1_of_s_eq_add blockB1Case3Rule (by decide) hadd, blockB1Case3Rule_def]
    clear hadd
    decide
  have hinv : (1 - 2 : ZMod 5)⁻¹ = 4 :=
    ZMod.inv_eq_of_mul_eq_one 5 (1 - 2) 4 (by decide)
  have hpaper : (((1 : ZMod 5) ^ 3 - 2 ^ 3) / (1 - 2)) * 2 = 4 := by
    rw [div_eq_mul_inv, hinv]
    decide
  refine ⟨by rw [blockB1Case3Rule_def]; decide, hadd,
    by rw [blockB1Case3Rule_def]; decide, hdet, hpaper, ?_⟩
  rw [hdet, hpaper]
  decide

/-- Counterexample for `blockB1` Case 4 (`n = 3`, `ZMod 5`, `w = ⟨1, 1, 1, 1, 1, 2, 1, 1⟩`):
`e = 1, g = 1, f = 2 = e + g`, true determinant is `2`, while the source formula gives `3`. -/
theorem blockB1_case4_counterexample :
    blockB1Case4Rule.se * blockB1Case4Rule.sw ≠ 0 ∧
      blockB1Case4Rule.s = blockB1Case4Rule.se + blockB1Case4Rule.sw ∧
      blockB1Case4Rule.se = blockB1Case4Rule.sw ∧
      (blockB1 blockB1Case4Rule 3 (by decide)).det = 2 ∧
      (3 : ZMod 5) * 1 ^ 3 = 3 ∧
      (blockB1 blockB1Case4Rule 3 (by decide)).det ≠ (3 : ZMod 5) * 1 ^ 3 := by
  have hadd : blockB1Case4Rule.s = blockB1Case4Rule.se + blockB1Case4Rule.sw := by
    rw [blockB1Case4Rule_def]; decide
  have heq : blockB1Case4Rule.se = blockB1Case4Rule.sw := by
    rw [blockB1Case4Rule_def]
  have hdet : (blockB1 blockB1Case4Rule 3 (by decide)).det = 2 := by
    rw [det_blockB1_of_s_eq_add_of_eq blockB1Case4Rule (by decide) hadd heq, blockB1Case4Rule_def]
    clear hadd heq
    decide
  have hpaper : (3 : ZMod 5) * 1 ^ 3 = 3 := by decide
  refine ⟨by rw [blockB1Case4Rule_def]; decide, hadd, heq, hdet, hpaper, ?_⟩
  rw [hdet, hpaper]
  decide

end Erratum2Determinants

/-! ### 3. Erratum 3: Section 4 Fixed-Point Proposition Case 2 (`h = 0`, `d = -1`) -/

section Erratum3FixedPoints

/-- Explicit `3 × 3` configuration `(0, 0, 0; 0, 0, 0; 1, 2, 1)` over `ZMod 3`. -/
def fixedPointCounterexampleConfig : Matrix (Fin 3) (Fin 3) (ZMod 3) :=
  mat3 0 0 0 0 0 0 1 2 1

theorem fixedPointCounterexampleConfig_def :
    fixedPointCounterexampleConfig = mat3 0 0 0 0 0 0 1 2 1 := by rfl

/-- The configuration `(0, 0, 0; 0, 0, 0; 1, 2, 1)` is nonzero and fixed by
`mooreStep 3 3 phiBC (MooreRule.vonNeumann (1 : ZMod 3) 2 0 0)`. -/
theorem fixedPointCounterexample_mem_fixedPoints :
    configToVec (ZMod 3) 3 3 fixedPointCounterexampleConfig ≠ 0 ∧
      mooreStep 3 3 phiBC (MooreRule.vonNeumann (1 : ZMod 3) 2 0 0)
        fixedPointCounterexampleConfig = fixedPointCounterexampleConfig ∧
      configToVec (ZMod 3) 3 3 fixedPointCounterexampleConfig ∈
        fixedPoints 3 3 phiBC (MooreRule.vonNeumann (1 : ZMod 3) 2 0 0) := by
  have hne : configToVec (ZMod 3) 3 3 fixedPointCounterexampleConfig ≠ 0 := by
    intro hz
    have hentry := congrFun hz (finProdFinEquiv (2, 0))
    rw [configToVec_apply_prod, fixedPointCounterexampleConfig_def, mat3_apply] at hentry
    exact absurd hentry (by decide)
  have hstep :
      mooreStep 3 3 phiBC (MooreRule.vonNeumann (1 : ZMod 3) 2 0 0)
        fixedPointCounterexampleConfig = fixedPointCounterexampleConfig := by
    ext i j
    rw [mooreStep_apply]
    simp only [MooreRule.vonNeumann_nw, MooreRule.vonNeumann_n, MooreRule.vonNeumann_ne,
      MooreRule.vonNeumann_e, MooreRule.vonNeumann_se, MooreRule.vonNeumann_s,
      MooreRule.vonNeumann_sw, MooreRule.vonNeumann_w, zero_mul, zero_add, add_zero,
      ghostEval_def, ghostResolve_def, cornerResolve_sides, axisResolve_def, phiBC_def,
      fixedPointCounterexampleConfig_def, mat3_apply]
    fin_cases i <;> fin_cases j <;> decide
  have hmem : configToVec (ZMod 3) 3 3 fixedPointCounterexampleConfig ∈
      fixedPoints 3 3 phiBC (MooreRule.vonNeumann (1 : ZMod 3) 2 0 0) :=
    (configToVec_mem_fixedPoints_iff phiBC _ _).mpr hstep
  exact ⟨hne, hstep, hmem⟩

/-- Counterexample for Section 4 Fixed-Point Proposition Case 2 (`m = 3, n = 3`, `ZMod 3`,
`b = 1`, `d = 2 = -1 ≠ 0, 1`, `f = 0, h = 0`): `fixedPoints ≠ {0}`. -/
theorem fixedPoints_h_zero_counterexample :
    (2 : ZMod 3) ≠ 0 ∧ (2 : ZMod 3) ≠ 1 ∧
      fixedPoints 3 3 phiBC (MooreRule.vonNeumann (1 : ZMod 3) 2 0 0) ≠ {0} := by
  refine ⟨by decide, by decide, fun hsing ↦ ?_⟩
  obtain ⟨hne, _, hmem⟩ := fixedPointCounterexample_mem_fixedPoints
  rw [hsing, Set.mem_singleton_iff] at hmem
  exact hne hmem

end Erratum3FixedPoints

/-! ### 4. Erratum 4: Lemma `\label{lem1}`, Remark `\label{rem2}`, and `T_R^{φ_{90°}}` -/

section Erratum4BlockRank

local instance instFactPrimeThreeErrata : Fact (Nat.Prime 3) := ⟨by decide⟩

/-- Literal second Schur term `-B 0 - A 0 * X⁻¹ * A 1` printed in Lemma `\label{lem1}`. -/
noncomputable def paperLem1P2 {R : Type*} [CommRing R] {n : ℕ}
    (A B : ℕ → Matrix (Fin n) (Fin n) R) (X : Matrix (Fin n) (Fin n) R) :
    Matrix (Fin n) (Fin n) R :=
  -B 0 - A 0 * X⁻¹ * A 1

theorem paperLem1P2_def {R : Type*} [CommRing R] {n : ℕ}
    (A B : ℕ → Matrix (Fin n) (Fin n) R) (X : Matrix (Fin n) (Fin n) R) :
    paperLem1P2 A B X = -B 0 - A 0 * X⁻¹ * A 1 := by rfl

/-- Literal Schur elimination sequence printed in Lemma `\label{lem1}`, with wrong sign in
`paperLem1P2` at step `1`. -/
noncomputable def paperLem1Seq {R : Type*} [CommRing R] {n : ℕ}
    (A B : ℕ → Matrix (Fin n) (Fin n) R) (X : Matrix (Fin n) (Fin n) R) :
    ℕ → Matrix (Fin n) (Fin n) R
  | 0 => A 0
  | 1 => paperLem1P2 A B X
  | k + 2 =>
    -(paperLem1Seq A B X k) * X⁻¹ * B (k + 1) -
      paperLem1Seq A B X (k + 1) * X⁻¹ * A (k + 2)

theorem paperLem1Seq_def {R : Type*} [CommRing R] {n : ℕ}
    (A B : ℕ → Matrix (Fin n) (Fin n) R) (X : Matrix (Fin n) (Fin n) R) :
    paperLem1Seq A B X = fun k ↦ match k with
      | 0 => A 0
      | 1 => paperLem1P2 A B X
      | k + 2 =>
        -(paperLem1Seq A B X k) * X⁻¹ * B (k + 1) -
          paperLem1Seq A B X (k + 1) * X⁻¹ * A (k + 2) := by
  ext k i j
  cases k with
  | zero => rfl
  | succ k => cases k <;> rfl

@[simp]
theorem paperLem1Seq_zero {R : Type*} [CommRing R] {n : ℕ}
    (A B : ℕ → Matrix (Fin n) (Fin n) R) (X : Matrix (Fin n) (Fin n) R) :
    paperLem1Seq A B X 0 = A 0 := by rfl

@[simp]
theorem paperLem1Seq_one {R : Type*} [CommRing R] {n : ℕ}
    (A B : ℕ → Matrix (Fin n) (Fin n) R) (X : Matrix (Fin n) (Fin n) R) :
    paperLem1Seq A B X 1 = paperLem1P2 A B X := by rfl

@[simp]
theorem paperLem1Seq_add_two {R : Type*} [CommRing R] {n : ℕ}
    (A B : ℕ → Matrix (Fin n) (Fin n) R) (X : Matrix (Fin n) (Fin n) R) (k : ℕ) :
    paperLem1Seq A B X (k + 2) =
      -(paperLem1Seq A B X k) * X⁻¹ * B (k + 1) -
        paperLem1Seq A B X (k + 1) * X⁻¹ * A (k + 2) := by rfl

/-- Counterexample for Lemma `\label{lem1}` (`m = 3, n = 3` over `ZMod 3`, `X = 1` invertible,
`A = 1`, `B = 2`): true rank is `6`, whereas `2 * 3 + (paperLem1Seq A B 1 2).rank = 9`. -/
theorem lem1_paper_counterexample :
    let A : ℕ → Matrix (Fin 3) (Fin 3) (ZMod 3) := fun _ ↦ 1
    let B : ℕ → Matrix (Fin 3) (Fin 3) (ZMod 3) := fun _ ↦ 2
    IsUnit (1 : Matrix (Fin 3) (Fin 3) (ZMod 3)) ∧
      (upperSuperBlockTridiag 3 3 A B 1).rank = 6 ∧
      2 * 3 + (paperLem1Seq A B 1 2).rank = 9 ∧
      (upperSuperBlockTridiag 3 3 A B 1).rank ≠ 2 * 3 + (paperLem1Seq A B 1 2).rank := by
  intro A B
  have h1inv : (1 : Matrix (Fin 3) (Fin 3) (ZMod 3))⁻¹ = 1 :=
    inv_eq_of_mul_eq_one_mat3 1 1 (by rw [Matrix.det_one]; exact isUnit_one) (Matrix.one_mul 1)
  have htrue_p : schurElimSeq A B (fun _ ↦ (1 : Matrix (Fin 3) (Fin 3) (ZMod 3))⁻¹) 2 = 0 := by
    rw [schurElimSeq_add_two, schurElimSeq_zero, schurElimSeq_one, h1inv]
    ext i j
    simp only [A, B, Matrix.sub_apply, Matrix.neg_apply, Matrix.mul_apply, Matrix.one_apply,
      Matrix.ofNat_apply, Fin.sum_univ_three, Matrix.zero_apply]
    fin_cases i <;> fin_cases j <;> decide
  have htrue : (upperSuperBlockTridiag 3 3 A B 1).rank = 6 := by
    rw [rank_upperSuperBlockTridiag (by decide : 2 ≤ 3) A B isUnit_one, htrue_p, Matrix.rank_zero]
  have hpaper_p : paperLem1Seq A B 1 2 = 1 := by
    rw [paperLem1Seq_add_two, paperLem1Seq_zero, paperLem1Seq_one, paperLem1P2_def, h1inv]
    ext i j
    simp only [A, B, Matrix.sub_apply, Matrix.neg_apply, Matrix.mul_apply, Matrix.one_apply,
      Matrix.ofNat_apply, Fin.sum_univ_three]
    fin_cases i <;> fin_cases j <;> decide
  have hpaper : 2 * 3 + (paperLem1Seq A B 1 2).rank = 9 := by
    rw [hpaper_p, Matrix.rank_one, Fintype.card_fin]
  refine ⟨isUnit_one, htrue, hpaper, ?_⟩
  omega

/-- Literal second Schur term `-A 0 * X⁻¹ * B 1` (`-A_1 X⁻¹ B_2`) printed in Remark
`\label{rem2}`. -/
noncomputable def paperRem2P2 {R : Type*} [CommRing R] {n : ℕ}
    (A B : ℕ → Matrix (Fin n) (Fin n) R) (X : Matrix (Fin n) (Fin n) R) :
    Matrix (Fin n) (Fin n) R :=
  -A 0 * X⁻¹ * B 1

theorem paperRem2P2_def {R : Type*} [CommRing R] {n : ℕ}
    (A B : ℕ → Matrix (Fin n) (Fin n) R) (X : Matrix (Fin n) (Fin n) R) :
    paperRem2P2 A B X = -A 0 * X⁻¹ * B 1 := by rfl

/-- Literal Schur elimination sequence printed in Remark `\label{rem2}`, using `paperRem2P2` at
step `1`. -/
noncomputable def paperRem2Seq {R : Type*} [CommRing R] {n : ℕ}
    (A B : ℕ → Matrix (Fin n) (Fin n) R) (X : Matrix (Fin n) (Fin n) R) :
    ℕ → Matrix (Fin n) (Fin n) R
  | 0 => A 0
  | 1 => paperRem2P2 A B X
  | k + 2 =>
    -(paperRem2Seq A B X k) * X⁻¹ * B (k + 1) -
      paperRem2Seq A B X (k + 1) * X⁻¹ * A (k + 2)

theorem paperRem2Seq_def {R : Type*} [CommRing R] {n : ℕ}
    (A B : ℕ → Matrix (Fin n) (Fin n) R) (X : Matrix (Fin n) (Fin n) R) :
    paperRem2Seq A B X = fun k ↦ match k with
      | 0 => A 0
      | 1 => paperRem2P2 A B X
      | k + 2 =>
        -(paperRem2Seq A B X k) * X⁻¹ * B (k + 1) -
          paperRem2Seq A B X (k + 1) * X⁻¹ * A (k + 2) := by
  ext k i j
  cases k with
  | zero => rfl
  | succ k => cases k <;> rfl

@[simp]
theorem paperRem2Seq_zero {R : Type*} [CommRing R] {n : ℕ}
    (A B : ℕ → Matrix (Fin n) (Fin n) R) (X : Matrix (Fin n) (Fin n) R) :
    paperRem2Seq A B X 0 = A 0 := by rfl

@[simp]
theorem paperRem2Seq_one {R : Type*} [CommRing R] {n : ℕ}
    (A B : ℕ → Matrix (Fin n) (Fin n) R) (X : Matrix (Fin n) (Fin n) R) :
    paperRem2Seq A B X 1 = paperRem2P2 A B X := by rfl

@[simp]
theorem paperRem2Seq_add_two {R : Type*} [CommRing R] {n : ℕ}
    (A B : ℕ → Matrix (Fin n) (Fin n) R) (X : Matrix (Fin n) (Fin n) R) (k : ℕ) :
    paperRem2Seq A B X (k + 2) =
      -(paperRem2Seq A B X k) * X⁻¹ * B (k + 1) -
        paperRem2Seq A B X (k + 1) * X⁻¹ * A (k + 2) := by rfl

/-- Counterexample for Remark `\label{rem2}` (`m = 3, n = 3` over `ZMod 3`, `X = 1` invertible,
`A = 1`, `B = 1`): true rank is `9`, whereas `2 * 3 + (paperRem2Seq A B 1 2).rank = 6`. -/
theorem rem2_paper_counterexample :
    let A : ℕ → Matrix (Fin 3) (Fin 3) (ZMod 3) := fun _ ↦ 1
    let B : ℕ → Matrix (Fin 3) (Fin 3) (ZMod 3) := fun _ ↦ 1
    IsUnit (1 : Matrix (Fin 3) (Fin 3) (ZMod 3)) ∧
      (lowerSubBlockTridiag 3 3 A B (fun _ ↦ 1)).rank = 9 ∧
      2 * 3 + (paperRem2Seq A B 1 2).rank = 6 ∧
      (lowerSubBlockTridiag 3 3 A B (fun _ ↦ 1)).rank ≠
        2 * 3 + (paperRem2Seq A B 1 2).rank := by
  intro A B
  have h1inv : (1 : Matrix (Fin 3) (Fin 3) (ZMod 3))⁻¹ = 1 :=
    inv_eq_of_mul_eq_one_mat3 1 1 (by rw [Matrix.det_one]; exact isUnit_one) (Matrix.one_mul 1)
  have htrue_p : schurElimSeq A B (fun _ ↦ (1 : Matrix (Fin 3) (Fin 3) (ZMod 3))⁻¹) 2 = -1 := by
    rw [schurElimSeq_add_two, schurElimSeq_zero, schurElimSeq_one, h1inv]
    ext i j
    simp only [A, B, Matrix.sub_apply, Matrix.neg_apply, Matrix.mul_apply, Matrix.one_apply,
      Fin.sum_univ_three]
    fin_cases i <;> fin_cases j <;> decide
  have htrue : (lowerSubBlockTridiag 3 3 A B (fun _ ↦ 1)).rank = 9 := by
    rw [rank_lowerSubBlockTridiag_const (by decide : 2 ≤ 3) A B isUnit_one, htrue_p]
    have hdet : (-1 : Matrix (Fin 3) (Fin 3) (ZMod 3)).det ≠ 0 := by
      rw [Matrix.det_neg, Matrix.det_one, Fintype.card_fin]
      decide
    rw [mat3_rank_eq_three _ hdet]
  have hpaper_p : paperRem2Seq A B 1 2 = 0 := by
    rw [paperRem2Seq_add_two, paperRem2Seq_zero, paperRem2Seq_one, paperRem2P2_def, h1inv]
    ext i j
    simp only [A, B, Matrix.sub_apply, Matrix.neg_apply, Matrix.mul_apply, Matrix.one_apply,
      Fin.sum_univ_three, Matrix.zero_apply]
    fin_cases i <;> fin_cases j <;> decide
  have hpaper : 2 * 3 + (paperRem2Seq A B 1 2).rank = 6 := by
    rw [hpaper_p, Matrix.rank_zero]
  refine ⟨isUnit_one, htrue, hpaper, ?_⟩
  omega

/-- Nonzero Moore rule `⟨1, 1, 1, 1, 1, 1, 2, 1⟩` over `ZMod 3` witnessing the `T_R^{φ_{90°}}`
rank discrepancy when both `C_2` and `D_2` are invertible. -/
def phi90CounterexampleRule : MooreRule (ZMod 3) := ⟨1, 1, 1, 1, 1, 1, 2, 1⟩

theorem phi90CounterexampleRule_def :
    phi90CounterexampleRule = ⟨1, 1, 1, 1, 1, 1, 2, 1⟩ := by rfl

/-- All 8 weights of `phi90CounterexampleRule` are nonzero over `ZMod 3`. -/
theorem phi90CounterexampleRule_nonzero :
    phi90CounterexampleRule.nw ≠ 0 ∧ phi90CounterexampleRule.n ≠ 0 ∧
      phi90CounterexampleRule.ne ≠ 0 ∧ phi90CounterexampleRule.e ≠ 0 ∧
      phi90CounterexampleRule.se ≠ 0 ∧ phi90CounterexampleRule.s ≠ 0 ∧
      phi90CounterexampleRule.sw ≠ 0 ∧ phi90CounterexampleRule.w ≠ 0 := by
  rw [phi90CounterexampleRule_def]
  decide

private theorem phi90CE_blocks :
    blockA2 phi90CounterexampleRule 3 (by decide) = mat3 0 2 0 1 0 1 0 1 0 ∧
      blockB2 phi90CounterexampleRule 3 (by decide) = mat3 1 0 0 2 1 1 0 2 1 ∧
      blockC2 phi90CounterexampleRule 3 (by decide) = mat3 1 2 0 1 1 1 0 1 1 ∧
      blockD2 phi90CounterexampleRule 3 (by decide) = mat3 2 2 0 0 2 2 0 0 2 ∧
      blockF2 phi90CounterexampleRule 3 (by decide) = mat3 1 1 0 2 1 1 0 2 1 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
    (ext i j; simp only [blockA2_apply, blockB2_apply, blockC2_apply, blockD2_apply,
      blockF2_apply, phi90CounterexampleRule_def, mat3_apply]; fin_cases i <;> fin_cases j <;>
      decide)

private theorem phi90CE_inverses :
    IsUnit (blockC2 phi90CounterexampleRule 3 (by decide)) ∧
      IsUnit (blockD2 phi90CounterexampleRule 3 (by decide)) ∧
      (blockC2 phi90CounterexampleRule 3 (by decide))⁻¹ = mat3 0 1 2 2 1 2 1 2 2 ∧
      (blockD2 phi90CounterexampleRule 3 (by decide))⁻¹ = mat3 2 1 2 0 2 1 0 0 2 := by
  obtain ⟨_, _, hC2, hD2, _⟩ := phi90CE_blocks
  have hdetC : (blockC2 phi90CounterexampleRule 3 (by decide)).det = 1 := by
    rw [hC2, Matrix.det_fin_three]; simp only [mat3_apply]; clear hC2 hD2; decide
  have hdetD : (blockD2 phi90CounterexampleRule 3 (by decide)).det = 2 := by
    rw [hD2, Matrix.det_fin_three]; simp only [mat3_apply]; clear hC2 hD2 hdetC; decide
  have huCdet : IsUnit (blockC2 phi90CounterexampleRule 3 (by decide)).det := by
    rw [hdetC]; exact isUnit_one
  have huDdet : IsUnit (blockD2 phi90CounterexampleRule 3 (by decide)).det := by
    rw [hdetD]; exact ⟨⟨2, 2, by decide, by decide⟩, rfl⟩
  have huC : IsUnit (blockC2 phi90CounterexampleRule 3 (by decide)) :=
    (Matrix.isUnit_iff_isUnit_det _).mpr huCdet
  have huD : IsUnit (blockD2 phi90CounterexampleRule 3 (by decide)) :=
    (Matrix.isUnit_iff_isUnit_det _).mpr huDdet
  have hmulC : blockC2 phi90CounterexampleRule 3 (by decide) * mat3 0 1 2 2 1 2 1 2 2 = 1 := by
    rw [hC2]; ext i j
    simp only [Matrix.mul_apply, Matrix.one_apply, Fin.sum_univ_three, mat3_apply]
    fin_cases i <;> fin_cases j <;> (clear hC2 hD2 hdetC hdetD huCdet huDdet huC huD; decide)
  have hmulD : blockD2 phi90CounterexampleRule 3 (by decide) * mat3 2 1 2 0 2 1 0 0 2 = 1 := by
    rw [hD2]; ext i j
    simp only [Matrix.mul_apply, Matrix.one_apply, Fin.sum_univ_three, mat3_apply]
    fin_cases i <;> fin_cases j <;>
      (clear hC2 hD2 hdetC hdetD huCdet huDdet huC huD hmulC; decide)
  exact ⟨huC, huD, inv_eq_of_mul_eq_one_mat3 _ _ huCdet hmulC,
    inv_eq_of_mul_eq_one_mat3 _ _ huDdet hmulD⟩

private theorem phi90CE_schur_true :
    schurElimSeq (fun _ ↦ blockA2 phi90CounterexampleRule 3 (by decide))
        (phi90SupSeq phi90CounterexampleRule 3 (by decide))
        (fun k ↦ (phi90SubSeq 3 phi90CounterexampleRule 3 (by decide) k)⁻¹) 2 =
      mat3 0 2 2 1 1 1 2 2 0 := by
  obtain ⟨hA2, hB2, _, _, hF2⟩ := phi90CE_blocks
  obtain ⟨_, _, hCinv, hDinv⟩ := phi90CE_inverses
  have hP1 :
      schurElimSeq (fun _ ↦ blockA2 phi90CounterexampleRule 3 (by decide))
          (phi90SupSeq phi90CounterexampleRule 3 (by decide))
          (fun k ↦ (phi90SubSeq 3 phi90CounterexampleRule 3 (by decide) k)⁻¹) 1 =
        mat3 2 1 1 2 1 1 2 2 0 := by
    rw [schurElimSeq_one, phi90SupSeq_zero, phi90SubSeq_apply]
    simp only [Nat.reduceEqDiff, ↓reduceIte, hA2, hF2, hCinv]
    ext i j; simp only [Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_three, mat3_apply]
    fin_cases i <;> fin_cases j <;> (clear hA2 hB2 hF2 hCinv hDinv; decide)
  rw [schurElimSeq_add_two, schurElimSeq_zero, hP1, phi90SupSeq_succ]
  simp only [phi90SubSeq_apply, Nat.reduceEqDiff, ↓reduceIte, hA2, hB2, hCinv, hDinv]
  ext i j
  simp only [Matrix.sub_apply, Matrix.neg_apply, Matrix.mul_apply, Fin.sum_univ_three, mat3_apply]
  fin_cases i <;> fin_cases j <;> (clear hA2 hB2 hF2 hCinv hDinv hP1; decide)

private theorem phi90CE_schur_const :
    schurElimSeq (fun _ ↦ blockA2 phi90CounterexampleRule 3 (by decide))
        (phi90SupSeq phi90CounterexampleRule 3 (by decide))
        (fun _ ↦ (blockC2 phi90CounterexampleRule 3 (by decide))⁻¹) 2 =
      mat3 2 0 1 0 2 0 1 0 2 := by
  obtain ⟨hA2, hB2, _, _, hF2⟩ := phi90CE_blocks
  obtain ⟨_, _, hCinv, _⟩ := phi90CE_inverses
  have hP1 :
      schurElimSeq (fun _ ↦ blockA2 phi90CounterexampleRule 3 (by decide))
          (phi90SupSeq phi90CounterexampleRule 3 (by decide))
          (fun _ ↦ (blockC2 phi90CounterexampleRule 3 (by decide))⁻¹) 1 =
        mat3 2 1 1 2 1 1 2 2 0 := by
    rw [schurElimSeq_one, phi90SupSeq_zero, hA2, hF2, hCinv]
    ext i j; simp only [Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_three, mat3_apply]
    fin_cases i <;> fin_cases j <;> (clear hA2 hB2 hF2 hCinv; decide)
  rw [schurElimSeq_add_two, schurElimSeq_zero, hP1, phi90SupSeq_succ, hA2, hB2, hCinv]
  ext i j
  simp only [Matrix.sub_apply, Matrix.neg_apply, Matrix.mul_apply, Fin.sum_univ_three, mat3_apply]
  fin_cases i <;> fin_cases j <;> (clear hA2 hB2 hF2 hCinv hP1; decide)

private theorem phi90CE_paperRem2 :
    paperRem2Seq (fun _ ↦ blockA2 phi90CounterexampleRule 3 (by decide))
        (phi90SupSeq phi90CounterexampleRule 3 (by decide))
        (blockC2 phi90CounterexampleRule 3 (by decide)) 2 =
      mat3 1 0 0 1 1 1 2 0 0 := by
  obtain ⟨hA2, hB2, _, _, _⟩ := phi90CE_blocks
  obtain ⟨_, _, hCinv, _⟩ := phi90CE_inverses
  have hP1 :
      paperRem2Seq (fun _ ↦ blockA2 phi90CounterexampleRule 3 (by decide))
          (phi90SupSeq phi90CounterexampleRule 3 (by decide))
          (blockC2 phi90CounterexampleRule 3 (by decide)) 1 =
        mat3 1 2 0 2 1 2 2 1 0 := by
    rw [paperRem2Seq_one, paperRem2P2_def, phi90SupSeq_succ, hA2, hB2, hCinv]
    ext i j; simp only [Matrix.neg_apply, Matrix.mul_apply, Fin.sum_univ_three, mat3_apply]
    fin_cases i <;> fin_cases j <;> (clear hA2 hB2 hCinv; decide)
  rw [paperRem2Seq_add_two, paperRem2Seq_zero, hP1, phi90SupSeq_succ, hA2, hB2, hCinv]
  ext i j
  simp only [Matrix.sub_apply, Matrix.neg_apply, Matrix.mul_apply, Fin.sum_univ_three, mat3_apply]
  fin_cases i <;> fin_cases j <;> (clear hA2 hB2 hCinv hP1; decide)

/-- Counterexample for the `T_R^{φ_{90°}}` rank theorem (`m = 3, n = 3` over `ZMod 3`,
`w = ⟨1, 1, 1, 1, 1, 1, 2, 1⟩` with all 8 weights nonzero): both `blockC2` and `blockD2` are
invertible, true `(ruleMatrix 3 3 phi90BC w).rank = 9` (reversible), whereas both the
constant-`C_2⁻¹` `schurElimSeq` formula and the literal `paperRem2Seq` formula evaluate to `8`. -/
theorem phi90_rank_counterexample :
    let w := phi90CounterexampleRule
    IsUnit (blockC2 w 3 (by decide)) ∧
      IsUnit (blockD2 w 3 (by decide)) ∧
      (ruleMatrix 3 3 phi90BC w).rank = 9 ∧
      2 * 3 +
          (schurElimSeq (fun _ ↦ blockA2 w 3 (by decide)) (phi90SupSeq w 3 (by decide))
            (fun _ ↦ (blockC2 w 3 (by decide))⁻¹) 2).rank = 8 ∧
      2 * 3 +
          (paperRem2Seq (fun _ ↦ blockA2 w 3 (by decide)) (phi90SupSeq w 3 (by decide))
            (blockC2 w 3 (by decide)) 2).rank = 8 ∧
      (ruleMatrix 3 3 phi90BC w).rank ≠
        2 * 3 +
          (schurElimSeq (fun _ ↦ blockA2 w 3 (by decide)) (phi90SupSeq w 3 (by decide))
            (fun _ ↦ (blockC2 w 3 (by decide))⁻¹) 2).rank := by
  intro w
  obtain ⟨huC, huD, _, _⟩ := phi90CE_inverses
  have htrue_det :
      (schurElimSeq (fun _ ↦ blockA2 w 3 (by decide)) (phi90SupSeq w 3 (by decide))
        (fun k ↦ (phi90SubSeq 3 w 3 (by decide) k)⁻¹) 2).det ≠ 0 := by
    dsimp only [w]
    rw [phi90CE_schur_true, Matrix.det_fin_three]; simp only [mat3_apply]
    clear * -
    decide
  have htrue_rank : (ruleMatrix 3 3 phi90BC w).rank = 9 := by
    rw [rank_ruleMatrix_phi90BC_of_isUnit (by decide) (by decide) w huC huD,
      mat3_rank_eq_three _ htrue_det]
  have hconst_det0 : (mat3 (2 : ZMod 3) 0 1 0 2 0 1 0 2).det = 0 := by
    rw [Matrix.det_fin_three]; simp only [mat3_apply]; clear * -; decide
  have hconst_sub :
      ((mat3 (2 : ZMod 3) 0 1 0 2 0 1 0 2).submatrix ![0, 1] ![0, 1]).det ≠ 0 := by
    rw [Matrix.det_fin_two]; simp only [Matrix.submatrix_apply, mat3_apply]; clear * -; decide
  have hconst_rank :
      (schurElimSeq (fun _ ↦ blockA2 w 3 (by decide)) (phi90SupSeq w 3 (by decide))
        (fun _ ↦ (blockC2 w 3 (by decide))⁻¹) 2).rank = 2 := by
    dsimp only [w]
    rw [phi90CE_schur_const]
    exact mat3_rank_eq_two _ hconst_det0 ![0, 1] ![0, 1] hconst_sub
  have hrem2_det0 : (mat3 (1 : ZMod 3) 0 0 1 1 1 2 0 0).det = 0 := by
    rw [Matrix.det_fin_three]; simp only [mat3_apply]; clear * -; decide
  have hrem2_sub :
      ((mat3 (1 : ZMod 3) 0 0 1 1 1 2 0 0).submatrix ![0, 1] ![0, 1]).det ≠ 0 := by
    rw [Matrix.det_fin_two]; simp only [Matrix.submatrix_apply, mat3_apply]; clear * -; decide
  have hrem2_rank :
      (paperRem2Seq (fun _ ↦ blockA2 w 3 (by decide)) (phi90SupSeq w 3 (by decide))
        (blockC2 w 3 (by decide)) 2).rank = 2 := by
    dsimp only [w]
    rw [phi90CE_paperRem2]
    exact mat3_rank_eq_two _ hrem2_det0 ![0, 1] ![0, 1] hrem2_sub
  refine ⟨huC, huD, htrue_rank, by rw [hconst_rank], by rw [hrem2_rank], ?_⟩
  rw [htrue_rank, hconst_rank]
  decide

end Erratum4BlockRank

/-! ### 5. Erratum 5: Example `\label{ex1}` (`4 × 3` over `ZMod 3`) -/

section Erratum5Ex1

/-- Literal `3 × 3` matrix `D_1` printed in Example `\label{ex1}`, with `(2, 1)` entry `0`. -/
def paperEx1D1 : Matrix (Fin 3) (Fin 3) (ZMod 3) :=
  mat3 2 0 0 2 2 2 0 0 2

theorem paperEx1D1_def : paperEx1D1 = mat3 2 0 0 2 2 2 0 0 2 := by rfl

/-- Literal `3 × 3` matrix `P_4` printed in Example `\label{ex1}`, with third row `[0, 2, 1]`. -/
def paperEx1P4 : Matrix (Fin 3) (Fin 3) (ZMod 3) :=
  mat3 2 0 1 1 1 1 0 2 1

theorem paperEx1P4_def : paperEx1P4 = mat3 2 0 1 1 1 1 0 2 1 := by rfl

/-- In Example `\label{ex1}`, `blockD1 ex1Rule 3` has `(2, 1)` entry `1` whereas `paperEx1D1`
has `0`. -/
theorem ex1_blockD1_counterexample :
    blockD1 ex1Rule 3 (by decide) 2 1 = 1 ∧
      paperEx1D1 2 1 = 0 ∧
      blockD1 ex1Rule 3 (by decide) ≠ paperEx1D1 := by
  have h1 : blockD1 ex1Rule 3 (by decide) 2 1 = 1 := by
    rw [blockD1_ex1, mat3_apply]; decide
  have h0 : paperEx1D1 2 1 = 0 := by
    rw [paperEx1D1_def, mat3_apply]; decide
  refine ⟨h1, h0, fun heq ↦ ?_⟩
  have h21 := congrFun₂ heq 2 1
  rw [h1, h0] at h21
  exact absurd h21 (by decide)

/-- The printed `paperEx1P4` has determinant `0` and rank `2` (giving apparent rank `11 ≠ 12`),
whereas the true `ruleMatrix 4 3 phiBC ex1Rule` has full rank `12`, is reversible, and has no
Garden of Eden configurations. -/
theorem ex1_paper_counterexample :
    paperEx1P4.det = 0 ∧
      paperEx1P4.rank = 2 ∧
      (4 - 1) * 3 + paperEx1P4.rank = 11 ∧
      (4 - 1) * 3 + paperEx1P4.rank ≠ 12 ∧
      (ruleMatrix 4 3 phiBC ex1Rule).rank = 12 ∧
      IsReversible 4 3 phiBC ex1Rule ∧
      ¬ ∃ C : Matrix (Fin 4) (Fin 3) (ZMod 3), IsGardenOfEden phiBC ex1Rule C := by
  have hdet0 : paperEx1P4.det = 0 := by
    rw [paperEx1P4_def, Matrix.det_fin_three]
    simp only [mat3_apply]
    decide
  have hsub : (paperEx1P4.submatrix ![0, 1] ![0, 1]).det ≠ 0 := by
    rw [paperEx1P4_def, Matrix.det_fin_two]
    simp only [Matrix.submatrix_apply, mat3_apply]
    clear hdet0
    decide
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  have hrank2 : paperEx1P4.rank = 2 :=
    mat3_rank_eq_two paperEx1P4 hdet0 ![0, 1] ![0, 1] hsub
  refine ⟨hdet0, hrank2, by rw [hrank2], by rw [hrank2]; decide,
    rank_ex1, isReversible_ex1, no_gardenOfEden_ex1⟩

end Erratum5Ex1

end Papers.arxiv_2406_06195
