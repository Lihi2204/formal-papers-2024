module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guanhang Lei, Zhen Lei, Lei Shi, Chenyu
   Zeng, "An Efficient Deep Learning Approach for Approximating Parameter-to-Solution Maps of
   PDEs", arXiv:2404.06834, https://arxiv.org/abs/2404.06834. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2404_06834.ParametricMapApprox

/-!
# Parametric Map Complexity Bounds and Uniform Approximation Theorems

This module completes the formalization of Section 4.2's main complexity and approximation results
(`prop: inv BTB` and `main theorem: approximate parametric map`) in Lean under standard Lean
axioms:

1. **Universal $(\alpha, \beta, \gamma)$-Dependent Complexity Constants**:
   * Explicit positive constants `cParaDepth` ($C_L^{\mathbf{c}} > 0$) and `cParaParam`
     ($C_M^{\mathbf{c}} > 0$) depending only on $(\alpha, \beta, \gamma)$.
   * Depth bound `length_parametricMapNet_le` and nonzero $\ell_0$ parameter bound
     `nnzCount_parametricMapNet_le` for `parametricMapNet` on $\varepsilon \in (0, 1/4)$.
2. **Main Existence & Basis-Uniform Theorems**:
   * `exists_reluNet_invGram_uniform`: Proposition 3 (`prop: inv BTB`) with $(\alpha, \beta)$-only
     constants $C_L^B, C_M^B > 0$ quantified uniformly across all $p, N, n_{\mathrm{POD}},
     \mathcal{D}, A$, and families of reduced bases $\mathcal{V}$.
   * `exists_reluNet_parametricMap` and `exists_reluNet_parametricMap_uniform`: Theorem 1
     (`main theorem: approximate parametric map`) with $(\alpha, \beta, \gamma)$-only constants
     $C_L^{\mathbf{c}}, C_M^{\mathbf{c}} > 0$ quantified uniformly across all $p, N,
     n_{\mathrm{POD}}, \mathcal{D}, A, \mathbf{fg}$, and families of reduced bases $\mathcal{V}$.

## Main declarations

* `Papers.arxiv_2404_06834.cParaDepth`, `Papers.arxiv_2404_06834.cParaDepth_pos`
* `Papers.arxiv_2404_06834.cParaParam`, `Papers.arxiv_2404_06834.cParaParam_pos`
* `Papers.arxiv_2404_06834.length_parametricMapNet_le`
* `Papers.arxiv_2404_06834.nnzCount_parametricMapNet_le`
* `Papers.arxiv_2404_06834.exists_reluNet_invGram_uniform`
* `Papers.arxiv_2404_06834.exists_reluNet_parametricMap`
* `Papers.arxiv_2404_06834.exists_reluNet_parametricMap_uniform`

## Source correspondence

* Section 4.2, Proposition 3 (`prop: inv BTB`): `exists_reluNet_invGram_uniform`.
* Section 4.2, Theorem 1 (`main theorem: approximate parametric map`, parts 1--3):
  `cParaDepth`, `cParaParam`, `length_parametricMapNet_le`, `nnzCount_parametricMapNet_le`,
  `exists_reluNet_parametricMap`, `exists_reluNet_parametricMap_uniform`.

## Formalization Notes

None.
-/

public section

open scoped Matrix Matrix.Norms.L2Operator

namespace Papers.arxiv_2404_06834

/-! ### 1. Universal $(\alpha, \beta, \gamma)$-Dependent Complexity Constants -/

private lemma logb_two_sqrt {d : ℝ} (hd : 0 < d) :
    Real.logb 2 (Real.sqrt d) = (1 / 2) * Real.logb 2 d := by
  have hsq : Real.logb 2 ((Real.sqrt d) ^ 2) = 2 * Real.logb 2 (Real.sqrt d) := by
    rw [Real.logb_pow]; norm_num
  rw [Real.sq_sqrt hd.le] at hsq
  linarith

private noncomputable def paraMapK4 (α γ : ℝ) : ℝ :=
  max 1 (6 * α * γ)

private noncomputable def paraMapC3M (α β γ : ℝ) : ℝ :=
  Real.logb 2 (max 12 (max (12 / β ^ 2) (4 / (α * γ)))) / 2 + 1

private noncomputable def paraMapZ1Max (α γ : ℝ) : ℝ :=
  max 1 (α + γ + max (α / 4) (Real.sqrt (α * γ) / 2) + max (γ / 4) (Real.sqrt (α * γ) / 2))

private noncomputable def paraMapZ2Max (α β γ : ℝ) : ℝ :=
  max 1 (1 / (24 * α * γ) + β ^ (-2 : ℤ) + α * max (γ / 4) (Real.sqrt (α * γ) / 2) +
    (γ + max (γ / 4) (Real.sqrt (α * γ) / 2)) * max (α / 4) (Real.sqrt (α * γ) / 2) +
    1 / 2 + α * γ)

private lemma paraMapK4_ge1 (α γ : ℝ) : 1 ≤ paraMapK4 α γ := le_max_left _ _

private lemma paraMapC3M_ge1 (α β γ : ℝ) : 1 ≤ paraMapC3M α β γ := by
  have : 0 ≤ Real.logb 2 (max 12 (max (12 / β ^ 2) (4 / (α * γ)))) :=
    Real.logb_nonneg (by norm_num) (by norm_num)
  dsimp [paraMapC3M]; linarith

private lemma paraMapZ1Max_ge1 (α γ : ℝ) : 1 ≤ paraMapZ1Max α γ := le_max_left _ _
private lemma paraMapZ2Max_ge1 (α β γ : ℝ) : 1 ≤ paraMapZ2Max α β γ := le_max_left _ _

private noncomputable def paraMapDepthC1 (α β γ : ℝ) : ℝ :=
  cMult * (2 + Real.logb 2 (paraMapZ2Max α β γ) / 2)

private noncomputable def paraMapDepthC2 (α β γ : ℝ) : ℝ :=
  cInvGramDepthK (paraMapK4 α γ) α β

private noncomputable def paraMapDepthC3 (α β γ : ℝ) : ℝ :=
  cMult * (paraMapC3M α β γ + 3 / 2 + Real.logb 2 (paraMapZ1Max α γ) / 2)

private noncomputable def paraMapParamP2 (α β γ : ℝ) : ℝ :=
  cInvGramParamK (paraMapK4 α γ) α β

/-- Universal $(\alpha, \beta, \gamma)$-dependent depth constant $C_L^{\mathbf{c}} > 0$
in Theorem 1. -/
noncomputable def cParaDepth (α β γ : ℝ) : ℝ :=
  paraMapDepthC1 α β γ + paraMapDepthC2 α β γ + paraMapDepthC3 α β γ

private lemma paraMapDepthC1_pos (α β γ : ℝ) : 0 < paraMapDepthC1 α β γ := by
  have hcM := cMult_pos
  have hZ : 0 ≤ Real.logb 2 (paraMapZ2Max α β γ) / 2 :=
    div_nonneg (Real.logb_nonneg (by norm_num) (paraMapZ2Max_ge1 α β γ)) (by norm_num)
  dsimp [paraMapDepthC1]; exact mul_pos hcM (by linarith)

private lemma paraMapDepthC2_pos {α β γ : ℝ} (hβ : 0 < β) (hβα : β < α) :
    0 < paraMapDepthC2 α β γ :=
  cInvGramDepthK_pos hβ hβα

private lemma paraMapDepthC3_pos (α β γ : ℝ) : 0 < paraMapDepthC3 α β γ := by
  have hcM := cMult_pos
  have hc3 := paraMapC3M_ge1 α β γ
  have hZ : 0 ≤ Real.logb 2 (paraMapZ1Max α γ) / 2 :=
    div_nonneg (Real.logb_nonneg (by norm_num) (paraMapZ1Max_ge1 α γ)) (by norm_num)
  dsimp [paraMapDepthC3]; exact mul_pos hcM (by linarith)

private lemma paraMapParamP2_pos {α β γ : ℝ} (hβ : 0 < β) (hβα : β < α) :
    0 < paraMapParamP2 α β γ :=
  cInvGramParamK_pos hβ hβα

lemma cParaDepth_pos {α β γ : ℝ} (hβ : 0 < β) (hβα : β < α) : 0 < cParaDepth α β γ :=
  add_pos (add_pos (paraMapDepthC1_pos α β γ) (paraMapDepthC2_pos hβ hβα))
    (paraMapDepthC3_pos α β γ)

/-- Universal $(\alpha, \beta, \gamma)$-dependent nonzero parameter constant $C_M^{\mathbf{c}} > 0$
in Theorem 1. -/
noncomputable def cParaParam (α β γ : ℝ) : ℝ :=
  2 * paraMapDepthC1 α β γ + 2 * paraMapParamP2 α β γ +
    12 * paraMapDepthC3 α β γ + 8 * paraMapDepthC2 α β γ

lemma cParaParam_pos {α β γ : ℝ} (hβ : 0 < β) (hβα : β < α) : 0 < cParaParam α β γ := by
  have h1 := paraMapDepthC1_pos α β γ
  have h2 := paraMapDepthC2_pos (γ := γ) hβ hβα
  have h3 := paraMapDepthC3_pos α β γ
  have hp2 := paraMapParamP2_pos (γ := γ) hβ hβα
  dsimp [cParaParam]
  linarith

/-! ### 2. Depth and Nonzero Parameter Bounds for `parametricMapNet` -/

private lemma paraMap_sub_bounds {α β γ ε : ℝ} {nPOD N : ℕ}
    (hβ : 0 < β) (hβα : β < α) (hγ : 0 < γ) (hε₀ : 0 < ε) (hε₁ : ε < 1 / 4)
    (hnPOD : 1 ≤ nPOD) (hnPOD_le : nPOD ≤ N) :
    let x := Real.logb 2 (1 / ε)
    let mulOuter := matMulNet (paraMapZ2 ε α β γ) (paraMapEps5 ε) nPOD nPOD 1
    let mulInner := matMulNet (paraMapZ1 ε α β γ) (paraMapEps3Mul ε α β γ) nPOD N 1
    (mulOuter.length : ℝ) ≤ paraMapDepthC1 α β γ * (x + Real.logb 2 (nPOD : ℝ)) ∧
      (nnzCount mulOuter : ℝ) ≤
        paraMapDepthC1 α β γ * (nPOD : ℝ) ^ 2 * (x + Real.logb 2 (nPOD : ℝ)) ∧
      1 / paraMapEps4 ε α γ ≤ paraMapK4 α γ * (1 / ε) ∧
      (mulInner.length : ℝ) ≤ paraMapDepthC3 α β γ * (x + Real.logb 2 (N : ℝ)) ∧
      (nnzCount mulInner : ℝ) ≤
        paraMapDepthC3 α β γ * (N : ℝ) * (nPOD : ℝ) * (x + Real.logb 2 (N : ℝ)) := by
  intro x mulOuter mulInner
  have hN : 1 ≤ N := hnPOD.trans hnPOD_le
  have hα : 0 < α := hβ.trans hβα
  have hx2 : 2 < x := two_lt_logb_one_div hε₀ hε₁
  have hb : (1 : ℝ) < 2 := by norm_num
  have hlogn_nn : 0 ≤ Real.logb 2 (nPOD : ℝ) := Real.logb_nonneg hb (by exact_mod_cast hnPOD)
  have hlogN_nn : 0 ≤ Real.logb 2 (N : ℝ) := Real.logb_nonneg hb (by exact_mod_cast hN)
  have hn_pos : (0 : ℝ) < (nPOD : ℝ) := by exact_mod_cast (Nat.succ_le_iff.mp hnPOD)
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (Nat.succ_le_iff.mp hN)
  have hlogn_le_N : Real.logb 2 (nPOD : ℝ) ≤ Real.logb 2 (N : ℝ) :=
    Real.logb_le_logb_of_le hb hn_pos (by exact_mod_cast hnPOD_le)
  have hε₁_pos : 0 < paraMapEps1 ε α β γ := paraMapEps1_pos hε₀ hα hβ hγ
  have hε₃M_pos : 0 < paraMapEps3Mul ε α β γ := paraMapEps3Mul_pos hε₀ hα hβ hγ
  have hε₃M_half : paraMapEps3Mul ε α β γ ≤ 1 / 2 := paraMapEps3Mul_le_half ε α β γ
  have hε₅_pos : 0 < paraMapEps5 ε := paraMapEps5_pos hε₀
  have hε₅_half : paraMapEps5 ε ≤ 1 / 2 := paraMapEps5_le_half hε₁
  have hZ₁_pos : 0 < paraMapZ1 ε α β γ := paraMapZ1_pos hε₀ hα hβ hγ
  have hZ₂_pos : 0 < paraMapZ2 ε α β γ := paraMapZ2_pos hε₀ hα hβ hγ
  have hε₁_bd : paraMapEps1 ε α β γ ≤ max (α / 4) (Real.sqrt (α * γ) / 2) := by
    rw [paraMapEps1_def]
    exact ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))).trans
      (le_max_left _ _)
  have hε₂_bd : paraMapEps2 ε α β γ ≤ max (γ / 4) (Real.sqrt (α * γ) / 2) := by
    rw [paraMapEps2_def]
    exact ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))).trans
      (le_max_left _ _)
  have hZ₂_le : max 1 (paraMapZ2 ε α β γ) ≤ paraMapZ2Max α β γ := by
    have hε₄_bd : paraMapEps4 ε α γ ≤ 1 / (24 * α * γ) := by
      rw [paraMapEps4_def]
      calc ε / (6 * α * γ) ≤ (1 / 4) / (6 * α * γ) :=
            div_le_div_of_nonneg_right hε₁.le (by positivity)
        _ = 1 / (24 * α * γ) := by ring
    have hadd : γ + paraMapEps2 ε α β γ ≤ γ + max (γ / 4) (Real.sqrt (α * γ) / 2) := by
      linarith [hε₂_bd]
    have hmult : (γ + paraMapEps2 ε α β γ) * paraMapEps1 ε α β γ ≤
        (γ + max (γ / 4) (Real.sqrt (α * γ) / 2)) * max (α / 4) (Real.sqrt (α * γ) / 2) :=
      mul_le_mul hadd hε₁_bd hε₁_pos.le (by positivity)
    have hZ₂_bd : paraMapZ2 ε α β γ ≤ 1 / (24 * α * γ) + β ^ (-2 : ℤ) +
        α * max (γ / 4) (Real.sqrt (α * γ) / 2) +
        (γ + max (γ / 4) (Real.sqrt (α * γ) / 2)) * max (α / 4) (Real.sqrt (α * γ) / 2) +
        1 / 2 + α * γ := by
      rw [paraMapZ2_def]
      linarith [mul_le_mul_of_nonneg_left hε₂_bd hα.le, hε₃M_half]
    exact max_le (paraMapZ2Max_ge1 α β γ) (hZ₂_bd.trans (le_max_right _ _))
  have hlogZ₂ : Real.logb 2 (max 1 (paraMapZ2 ε α β γ)) ≤
      (Real.logb 2 (paraMapZ2Max α β γ) / 2) * x :=
    (Real.logb_le_logb_of_le hb (by positivity) hZ₂_le).trans
      (real_logb_max_le_mul_logb_one_div hε₀ hε₁ (paraMapZ2Max_ge1 α β γ))
  have hlog_eps₅ : Real.logb 2 (1 / paraMapEps5 ε) ≤ 2 * x := by
    have hdiv : 1 / paraMapEps5 ε = 3 * (1 / ε) := by rw [paraMapEps5_def]; ring
    rw [hdiv, Real.logb_mul (by norm_num) (ne_of_gt (div_pos zero_lt_one hε₀))]
    have hlog3 : Real.logb 2 3 ≤ 2 := by
      calc Real.logb 2 3 ≤ Real.logb 2 4 :=
            Real.logb_le_logb_of_le hb (by norm_num : (0 : ℝ) < 3) (by norm_num : (3 : ℝ) ≤ 4)
        _ = 2 := by
            rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, Real.logb_pow, Real.logb_self_eq_one hb]
            norm_num
    linarith
  have hdim_out : Real.logb 2 ((nPOD : ℝ) * Real.sqrt ((nPOD * 1 : ℕ) : ℝ)) =
      (3 / 2) * Real.logb 2 (nPOD : ℝ) := by
    have hsq : Real.sqrt ((nPOD * 1 : ℕ) : ℝ) = Real.sqrt (nPOD : ℝ) := by simp
    rw [hsq, Real.logb_mul hn_pos.ne' (Real.sqrt_pos.mpr hn_pos).ne', logb_two_sqrt hn_pos]
    ring
  have houter_arg : Real.logb 2 (1 / paraMapEps5 ε) +
      Real.logb 2 ((nPOD : ℝ) * Real.sqrt ((nPOD * 1 : ℕ) : ℝ)) +
      Real.logb 2 (max 1 (paraMapZ2 ε α β γ)) ≤
      (2 + Real.logb 2 (paraMapZ2Max α β γ) / 2) * (x + Real.logb 2 (nPOD : ℝ)) := by
    rw [hdim_out]
    have hZ₂_nn : 0 ≤ Real.logb 2 (paraMapZ2Max α β γ) / 2 :=
      div_nonneg (Real.logb_nonneg hb (paraMapZ2Max_ge1 α β γ)) (by norm_num)
    have hZ₂_logn : 0 ≤ (Real.logb 2 (paraMapZ2Max α β γ) / 2) * Real.logb 2 (nPOD : ℝ) :=
      mul_nonneg hZ₂_nn hlogn_nn
    linarith
  have hcM := cMult_pos
  have houter_len : (mulOuter.length : ℝ) ≤
      paraMapDepthC1 α β γ * (x + Real.logb 2 (nPOD : ℝ)) := by
    have hm0 := length_matMulNet_le hnPOD hnPOD (le_refl 1) hZ₂_pos hε₅_pos hε₅_half
    exact hm0.trans ((mul_le_mul_of_nonneg_left houter_arg hcM.le).trans_eq (by
      dsimp [paraMapDepthC1]; ring))
  have houter_nnz : (nnzCount mulOuter : ℝ) ≤
      paraMapDepthC1 α β γ * (nPOD : ℝ) ^ 2 * (x + Real.logb 2 (nPOD : ℝ)) := by
    have hm0 := nnzCount_matMulNet_le hnPOD hnPOD (le_refl 1) hZ₂_pos hε₅_pos hε₅_half
    have hdim_cast : ((nPOD * nPOD * 1 : ℕ) : ℝ) = (nPOD : ℝ) ^ 2 := by push_cast; ring
    rw [hdim_cast] at hm0
    exact hm0.trans ((mul_le_mul_of_nonneg_left houter_arg (by positivity)).trans_eq (by
      dsimp [paraMapDepthC1]; ring))
  have hinv₄ : 1 / paraMapEps4 ε α γ ≤ paraMapK4 α γ * (1 / ε) := by
    rw [paraMapEps4_def]; dsimp [paraMapK4]
    have h1 : 1 / (ε / (6 * α * γ)) = (6 * α * γ) * (1 / ε) := by
      field_simp [hε₀.ne', hα.ne', hγ.ne']
    rw [h1]
    exact mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
  let K₃M := max 12 (max (12 / β ^ 2) (4 / (α * γ)))
  have hK₃M_ge12 : 12 ≤ K₃M := le_max_left _ _
  have hinv₃M : 1 / paraMapEps3Mul ε α β γ ≤ K₃M * (1 / ε) := by
    rw [paraMapEps3Mul_def, one_div]
    rcases le_total (ε * β ^ 2 / 12) (min (α * γ / 4) (1 / 2)) with h1 | h23
    · rw [min_eq_left h1, inv_div]
      calc 12 / (ε * β ^ 2) = (12 / β ^ 2) * (1 / ε) := by ring
        _ ≤ K₃M * (1 / ε) :=
          mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_right _ _)) (by positivity)
    · rw [min_eq_right h23]
      have h4_le : (4 : ℝ) ≤ 1 / ε := by rw [le_div_iff₀ hε₀]; linarith
      rcases le_total (α * γ / 4) (1 / 2) with h2 | h3
      · rw [min_eq_left h2, inv_div]
        have hag : 4 / (α * γ) ≤ K₃M := (le_max_right _ _).trans (le_max_right _ _)
        have hpos_ag : 0 < 4 / (α * γ) := div_pos (by norm_num) (mul_pos hα hγ)
        calc 4 / (α * γ) ≤ 4 / (α * γ) * (1 / ε) := by nlinarith
          _ ≤ K₃M * (1 / ε) := mul_le_mul_of_nonneg_right hag (by positivity)
      · rw [min_eq_right h3]
        calc ((1 / 2 : ℝ)⁻¹) = 2 := by norm_num
          _ ≤ 12 * (1 / ε) := by nlinarith
          _ ≤ K₃M * (1 / ε) := mul_le_mul_of_nonneg_right hK₃M_ge12 (by positivity)
  have hlogε₃M : Real.logb 2 (1 / paraMapEps3Mul ε α β γ) ≤ paraMapC3M α β γ * x :=
    logb_one_div_le_mul_of_le hε₀ hε₁ hε₃M_pos (by linarith) hinv₃M
  have hZ₁_le : max 1 (paraMapZ1 ε α β γ) ≤ paraMapZ1Max α γ := by
    have hZ₁_bd : paraMapZ1 ε α β γ ≤ α + γ + max (α / 4) (Real.sqrt (α * γ) / 2) +
        max (γ / 4) (Real.sqrt (α * γ) / 2) := by rw [paraMapZ1_def]; linarith
    exact max_le (paraMapZ1Max_ge1 α γ) (hZ₁_bd.trans (le_max_right _ _))
  have hlogZ₁ : Real.logb 2 (max 1 (paraMapZ1 ε α β γ)) ≤
      (Real.logb 2 (paraMapZ1Max α γ) / 2) * x :=
    (Real.logb_le_logb_of_le hb (by positivity) hZ₁_le).trans
      (real_logb_max_le_mul_logb_one_div hε₀ hε₁ (paraMapZ1Max_ge1 α γ))
  have hdim_in : Real.logb 2 ((N : ℝ) * Real.sqrt ((nPOD * 1 : ℕ) : ℝ)) ≤
      (3 / 2) * Real.logb 2 (N : ℝ) := by
    have hsq : Real.sqrt ((nPOD * 1 : ℕ) : ℝ) = Real.sqrt (nPOD : ℝ) := by simp
    rw [hsq, Real.logb_mul hN_pos.ne' (Real.sqrt_pos.mpr hn_pos).ne', logb_two_sqrt hn_pos]
    linarith
  have hinner_arg : Real.logb 2 (1 / paraMapEps3Mul ε α β γ) +
      Real.logb 2 ((N : ℝ) * Real.sqrt ((nPOD * 1 : ℕ) : ℝ)) +
      Real.logb 2 (max 1 (paraMapZ1 ε α β γ)) ≤
      (paraMapC3M α β γ + 3 / 2 + Real.logb 2 (paraMapZ1Max α γ) / 2) *
        (x + Real.logb 2 (N : ℝ)) := by
    have hc3_nn : 0 ≤ paraMapC3M α β γ := by linarith [paraMapC3M_ge1 α β γ]
    have hZ₁_nn : 0 ≤ Real.logb 2 (paraMapZ1Max α γ) / 2 :=
      div_nonneg (Real.logb_nonneg hb (paraMapZ1Max_ge1 α γ)) (by norm_num)
    have hx_c : 0 ≤ (paraMapC3M α β γ + Real.logb 2 (paraMapZ1Max α γ) / 2) *
        Real.logb 2 (N : ℝ) := mul_nonneg (by linarith) hlogN_nn
    linarith
  have hinner_len : (mulInner.length : ℝ) ≤
      paraMapDepthC3 α β γ * (x + Real.logb 2 (N : ℝ)) := by
    have hm0 := length_matMulNet_le hnPOD hN (le_refl 1) hZ₁_pos hε₃M_pos hε₃M_half
    exact hm0.trans ((mul_le_mul_of_nonneg_left hinner_arg hcM.le).trans_eq (by
      dsimp [paraMapDepthC3]; ring))
  have hinner_nnz : (nnzCount mulInner : ℝ) ≤
      paraMapDepthC3 α β γ * (N : ℝ) * (nPOD : ℝ) * (x + Real.logb 2 (N : ℝ)) := by
    have hm0 := nnzCount_matMulNet_le hnPOD hN (le_refl 1) hZ₁_pos hε₃M_pos hε₃M_half
    have hdim_cast : ((nPOD * N * 1 : ℕ) : ℝ) = (N : ℝ) * (nPOD : ℝ) := by push_cast; ring
    rw [hdim_cast] at hm0
    exact hm0.trans ((mul_le_mul_of_nonneg_left hinner_arg (by positivity)).trans_eq (by
      dsimp [paraMapDepthC3]; ring))
  exact ⟨houter_len, houter_nnz, hinv₄, hinner_len, hinner_nnz⟩

/-- Depth bound for `parametricMapNet` in Theorem 1. -/
theorem length_parametricMapNet_le {p N nPOD : ℕ} (ΦB_inv ΦB_rhs Φfg : NeuralNetwork.ANN)
    (hinB_inv : ΦB_inv.inDim = p) (houtB_inv : ΦB_inv.outDim = N * nPOD)
    (hinB_rhs : ΦB_rhs.inDim = p) (houtB_rhs : ΦB_rhs.outDim = N * nPOD)
    (hinfg : Φfg.inDim = p) (houtfg : Φfg.outDim = N)
    {α β γ ε : ℝ} (hβ : 0 < β) (hβα : β < α) (hγ : 0 < γ) (hε₀ : 0 < ε) (hε₁ : ε < 1 / 4)
    (hnPOD : 1 ≤ nPOD) (hnPOD_le : nPOD ≤ N) :
    ((parametricMapNet ΦB_inv ΦB_rhs Φfg hinB_inv houtB_inv hinB_rhs houtB_rhs hinfg houtfg
        α β γ ε).length : ℝ) ≤
      cParaDepth α β γ * Real.logb 2 (Real.logb 2 (1 / ε)) *
        (Real.logb 2 (1 / ε) + Real.logb 2 (nPOD : ℝ)) +
      cParaDepth α β γ * Real.logb 2 (N : ℝ) +
      (ΦB_inv.length : ℝ) + (ΦB_rhs.length : ℝ) + (Φfg.length : ℝ) := by
  obtain ⟨houter_len, _, hinv₄, hinner_len, _⟩ :=
    paraMap_sub_bounds hβ hβα hγ hε₀ hε₁ hnPOD hnPOD_le
  have hN : 1 ≤ N := hnPOD.trans hnPOD_le
  have hα : 0 < α := hβ.trans hβα
  let x := Real.logb 2 (1 / ε)
  let ll := Real.logb 2 x
  let ln := Real.logb 2 (nPOD : ℝ)
  let lN := Real.logb 2 (N : ℝ)
  have hx2 : 2 < x := two_lt_logb_one_div hε₀ hε₁
  have hll1 : 1 < ll := one_lt_logb_logb_one_div hε₀ hε₁
  have hb : (1 : ℝ) < 2 := by norm_num
  have hlogn_nn : 0 ≤ ln := Real.logb_nonneg hb (by exact_mod_cast hnPOD)
  have hlogN_nn : 0 ≤ lN := Real.logb_nonneg hb (by exact_mod_cast hN)
  have hinv_len := length_invGramNet_rescaled_le ΦB_inv hinB_inv houtB_inv hβ hβα hε₀ hε₁
    (paraMapEps4_pos hε₀ hα hγ) (paraMapK4_ge1 α γ) hinv₄ hnPOD hnPOD_le
  have hD2_eq : cInvGramDepthK (paraMapK4 α γ) α β = paraMapDepthC2 α β γ := rfl
  rw [hD2_eq] at hinv_len
  let invN := invGramNet ΦB_inv hinB_inv houtB_inv α β (paraMapEps4 ε α γ)
  let rhsN := reducedRhsProdNet ΦB_rhs Φfg hinB_rhs houtB_rhs hinfg houtfg
    (paraMapZ1 ε α β γ) (paraMapEps3Mul ε α β γ)
  let mulOuter := matMulNet (paraMapZ2 ε α β γ) (paraMapEps5 ε) nPOD nPOD 1
  let mulInner := matMulNet (paraMapZ1 ε α β γ) (paraMapEps3Mul ε α β γ) nPOD N 1
  have hrhs_len : (rhsN.length : ℝ) ≤
      paraMapDepthC3 α β γ * (x + lN) + (ΦB_rhs.length : ℝ) + (Φfg.length : ℝ) := by
    have heq : rhsN.length = mulInner.length + max ΦB_rhs.length Φfg.length :=
      length_reducedRhsProdNet _ _ _ _ _ _ _ _
    have hle : rhsN.length ≤ mulInner.length + ΦB_rhs.length + Φfg.length := by
      rw [heq]; omega
    have hcast : (rhsN.length : ℝ) ≤
        (mulInner.length : ℝ) + (ΦB_rhs.length : ℝ) + (Φfg.length : ℝ) := by exact_mod_cast hle
    linarith [hinner_len]
  have htot_le : ((parametricMapNet ΦB_inv ΦB_rhs Φfg hinB_inv houtB_inv hinB_rhs houtB_rhs
        hinfg houtfg α β γ ε).length : ℝ) ≤
      (mulOuter.length : ℝ) + (invN.length : ℝ) + (rhsN.length : ℝ) := by
    have heq : (parametricMapNet ΦB_inv ΦB_rhs Φfg hinB_inv houtB_inv hinB_rhs houtB_rhs
        hinfg houtfg α β γ ε).length = mulOuter.length + max invN.length rhsN.length :=
      length_parametricMapNet ΦB_inv ΦB_rhs Φfg hinB_inv houtB_inv hinB_rhs houtB_rhs
        hinfg houtfg α β γ ε
    have hle_nat : (parametricMapNet ΦB_inv ΦB_rhs Φfg hinB_inv houtB_inv hinB_rhs houtB_rhs
        hinfg houtfg α β γ ε).length ≤ mulOuter.length + invN.length + rhsN.length := by
      rw [heq]; omega
    exact_mod_cast hle_nat
  have hD₁_pos := paraMapDepthC1_pos α β γ
  have hD₃_pos := paraMapDepthC3_pos α β γ
  have h1 : paraMapDepthC1 α β γ * (x + ln) ≤ paraMapDepthC1 α β γ * ll * (x + ln) := by
    have hll_arg : x + ln ≤ ll * (x + ln) := le_mul_of_one_le_left (by linarith) hll1.le
    calc paraMapDepthC1 α β γ * (x + ln)
        ≤ paraMapDepthC1 α β γ * (ll * (x + ln)) := mul_le_mul_of_nonneg_left hll_arg hD₁_pos.le
      _ = paraMapDepthC1 α β γ * ll * (x + ln) := by ring
  have h3 : paraMapDepthC3 α β γ * (x + lN) ≤
      paraMapDepthC3 α β γ * ll * (x + ln) + paraMapDepthC3 α β γ * lN := by
    have hx_le : x ≤ ll * (x + ln) :=
      (by linarith : x ≤ x + ln).trans (le_mul_of_one_le_left (by linarith) hll1.le)
    have hm := mul_le_mul_of_nonneg_left (add_le_add_left hx_le lN) hD₃_pos.le
    linarith [show paraMapDepthC3 α β γ * (lN + ll * (x + ln)) =
      paraMapDepthC3 α β γ * ll * (x + ln) + paraMapDepthC3 α β γ * lN by ring]
  have hD₁_lN : 0 ≤ paraMapDepthC1 α β γ * lN := mul_nonneg hD₁_pos.le hlogN_nn
  have hc_eq1 : cParaDepth α β γ * ll * (x + ln) =
      (paraMapDepthC1 α β γ + paraMapDepthC2 α β γ + paraMapDepthC3 α β γ) * ll * (x + ln) := by
    rw [cParaDepth]
  have hc_eq2 : cParaDepth α β γ * lN =
      (paraMapDepthC1 α β γ + paraMapDepthC2 α β γ + paraMapDepthC3 α β γ) * lN := by
    rw [cParaDepth]
  change ((parametricMapNet ΦB_inv ΦB_rhs Φfg hinB_inv houtB_inv hinB_rhs houtB_rhs hinfg houtfg
      α β γ ε).length : ℝ) ≤
    cParaDepth α β γ * ll * (x + ln) + cParaDepth α β γ * lN +
      (ΦB_inv.length : ℝ) + (ΦB_rhs.length : ℝ) + (Φfg.length : ℝ)
  change (invN.length : ℝ) ≤
    paraMapDepthC2 α β γ * ll * (x + ln) + paraMapDepthC2 α β γ * lN +
      (ΦB_inv.length : ℝ) at hinv_len
  linarith [htot_le, houter_len, hinv_len, hrhs_len, h1, h3, hD₁_lN, hc_eq1, hc_eq2]

/-- Nonzero $\ell_0$ parameter bound for `parametricMapNet` in Theorem 1. -/
theorem nnzCount_parametricMapNet_le {p N nPOD : ℕ} (ΦB_inv ΦB_rhs Φfg : NeuralNetwork.ANN)
    (hinB_inv : ΦB_inv.inDim = p) (houtB_inv : ΦB_inv.outDim = N * nPOD)
    (hinB_rhs : ΦB_rhs.inDim = p) (houtB_rhs : ΦB_rhs.outDim = N * nPOD)
    (hinfg : Φfg.inDim = p) (houtfg : Φfg.outDim = N)
    {α β γ ε : ℝ} (hβ : 0 < β) (hβα : β < α) (hγ : 0 < γ) (hε₀ : 0 < ε) (hε₁ : ε < 1 / 4)
    (hnPOD : 1 ≤ nPOD) (hnPOD_le : nPOD ≤ N) :
    (nnzCount (parametricMapNet ΦB_inv ΦB_rhs Φfg hinB_inv houtB_inv hinB_rhs houtB_rhs
        hinfg houtfg α β γ ε) : ℝ) ≤
      cParaParam α β γ * (N : ℝ) * (nPOD : ℝ) ^ 2 *
        (Real.logb 2 (1 / ε) + Real.logb 2 (N : ℝ)) +
      cParaParam α β γ * (nPOD : ℝ) ^ 2 * Real.logb 2 (1 / ε) *
        (Real.logb 2 (Real.logb 2 (1 / ε)) + (nPOD : ℝ)) *
        (Real.logb 2 (1 / ε) + Real.logb 2 (nPOD : ℝ)) +
      cParaParam α β γ * (nPOD : ℝ) ^ 2 *
        Real.logb 2 (Real.logb 2 (1 / ε)) * Real.logb 2 (N : ℝ) +
      16 * (nnzCount ΦB_rhs : ℝ) + 16 * (nnzCount Φfg : ℝ) + 8 * (nnzCount ΦB_inv : ℝ) +
      80 * (N : ℝ) * (nPOD : ℝ) * (ΦB_rhs.length : ℝ) +
      80 * (N : ℝ) * (nPOD : ℝ) * (Φfg.length : ℝ) +
      16 * (nPOD : ℝ) ^ 2 * (ΦB_inv.length : ℝ) := by
  obtain ⟨_, houter_nnz, hinv₄, hinner_len, hinner_nnz⟩ :=
    paraMap_sub_bounds hβ hβα hγ hε₀ hε₁ hnPOD hnPOD_le
  have hN : 1 ≤ N := hnPOD.trans hnPOD_le
  have hα : 0 < α := hβ.trans hβα
  let x := Real.logb 2 (1 / ε)
  let ll := Real.logb 2 x
  let ln := Real.logb 2 (nPOD : ℝ)
  let lN := Real.logb 2 (N : ℝ)
  have hx2 : 2 < x := two_lt_logb_one_div hε₀ hε₁
  have hll1 : 1 < ll := one_lt_logb_logb_one_div hε₀ hε₁
  have hb : (1 : ℝ) < 2 := by norm_num
  have hn_one : (1 : ℝ) ≤ (nPOD : ℝ) := by exact_mod_cast hnPOD
  have hN_one : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hn_le_N : (nPOD : ℝ) ≤ (N : ℝ) := by exact_mod_cast hnPOD_le
  have hln_nn : 0 ≤ ln := Real.logb_nonneg hb hn_one
  have hlN_nn : 0 ≤ lN := Real.logb_nonneg hb hN_one
  have hn_le_sq : (nPOD : ℝ) ≤ (nPOD : ℝ) ^ 2 := by
    simpa [sq] using mul_le_mul_of_nonneg_left hn_one (by linarith : (0 : ℝ) ≤ (nPOD : ℝ))
  have hn2_le_Nn : (nPOD : ℝ) ^ 2 ≤ (N : ℝ) * (nPOD : ℝ) := by
    simpa [sq] using mul_le_mul_of_nonneg_right hn_le_N (by linarith : (0 : ℝ) ≤ (nPOD : ℝ))
  let invN := invGramNet ΦB_inv hinB_inv houtB_inv α β (paraMapEps4 ε α γ)
  let rhsN := reducedRhsProdNet ΦB_rhs Φfg hinB_rhs houtB_rhs hinfg houtfg
    (paraMapZ1 ε α β γ) (paraMapEps3Mul ε α β γ)
  let mulOuter := matMulNet (paraMapZ2 ε α β γ) (paraMapEps5 ε) nPOD nPOD 1
  let mulInner := matMulNet (paraMapZ1 ε α β γ) (paraMapEps3Mul ε α β γ) nPOD N 1
  have hraw : (nnzCount (parametricMapNet ΦB_inv ΦB_rhs Φfg hinB_inv houtB_inv hinB_rhs houtB_rhs
        hinfg houtfg α β γ ε) : ℝ) ≤
      2 * (nnzCount mulOuter : ℝ) + 2 * (nnzCount invN : ℝ) + 2 * (nnzCount rhsN : ℝ) +
        4 * ((nPOD : ℝ) ^ 2 + (nPOD : ℝ)) * ((invN.length : ℝ) + (rhsN.length : ℝ)) := by
    have h0 : nnzCount (parametricMapNet ΦB_inv ΦB_rhs Φfg hinB_inv houtB_inv hinB_rhs
        houtB_rhs hinfg houtfg α β γ ε) ≤
        2 * nnzCount mulOuter + 2 * nnzCount invN + 2 * nnzCount rhsN +
          4 * (nPOD * nPOD + nPOD) * max invN.length rhsN.length :=
      nnzCount_parametricMapNet_raw_le ΦB_inv ΦB_rhs Φfg hinB_inv houtB_inv hinB_rhs
        houtB_rhs hinfg houtfg α β γ ε
    have hmax : max invN.length rhsN.length ≤ invN.length + rhsN.length := by omega
    have h1 := h0.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ hmax) _)
    exact (Nat.cast_le.mpr h1).trans_eq (by push_cast; ring)
  have hrhs_nnz : (nnzCount rhsN : ℝ) ≤
      2 * (nnzCount mulInner : ℝ) + 2 * (nnzCount ΦB_rhs : ℝ) + 2 * (nnzCount Φfg : ℝ) +
        8 * (N : ℝ) * (nPOD : ℝ) * ((ΦB_rhs.length : ℝ) + (Φfg.length : ℝ)) := by
    have h0 : nnzCount rhsN ≤ 2 * nnzCount mulInner + 2 * nnzCount ΦB_rhs + 2 * nnzCount Φfg +
        4 * (N * nPOD + N) * max ΦB_rhs.length Φfg.length :=
      nnzCount_reducedRhsProdNet_le ΦB_rhs Φfg hinB_rhs houtB_rhs hinfg houtfg
        (paraMapZ1 ε α β γ) (paraMapEps3Mul ε α β γ)
    have hmax : max ΦB_rhs.length Φfg.length ≤ ΦB_rhs.length + Φfg.length := by omega
    have hdim : N * nPOD + N ≤ 2 * N * nPOD := by
      calc N * nPOD + N ≤ N * nPOD + N * nPOD :=
            Nat.add_le_add_left (Nat.le_mul_of_pos_right N hnPOD) _
        _ = 2 * N * nPOD := by ring
    have h1 : 4 * (N * nPOD + N) * max ΦB_rhs.length Φfg.length ≤
        8 * N * nPOD * (ΦB_rhs.length + Φfg.length) := by
      calc 4 * (N * nPOD + N) * max ΦB_rhs.length Φfg.length
          ≤ 4 * (2 * N * nPOD) * (ΦB_rhs.length + Φfg.length) :=
            Nat.mul_le_mul (Nat.mul_le_mul_left 4 hdim) hmax
        _ = 8 * N * nPOD * (ΦB_rhs.length + Φfg.length) := by ring
    have h2 := h0.trans (Nat.add_le_add_left h1 _)
    exact (Nat.cast_le.mpr h2).trans_eq (by push_cast; ring)
  have hinv_nnz := nnzCount_invGramNet_rescaled_le ΦB_inv hinB_inv houtB_inv hβ hβα hε₀ hε₁
    (paraMapEps4_pos hε₀ hα hγ) (paraMapK4_ge1 α γ) hinv₄ hnPOD hnPOD_le
  have hP2_eq : cInvGramParamK (paraMapK4 α γ) α β = paraMapParamP2 α β γ := rfl
  rw [hP2_eq] at hinv_nnz
  have hinv_len := length_invGramNet_rescaled_le ΦB_inv hinB_inv houtB_inv hβ hβα hε₀ hε₁
    (paraMapEps4_pos hε₀ hα hγ) (paraMapK4_ge1 α γ) hinv₄ hnPOD hnPOD_le
  have hD2_eq : cInvGramDepthK (paraMapK4 α γ) α β = paraMapDepthC2 α β γ := rfl
  rw [hD2_eq] at hinv_len
  have hrhs_len : (rhsN.length : ℝ) ≤
      paraMapDepthC3 α β γ * (x + lN) + (ΦB_rhs.length : ℝ) + (Φfg.length : ℝ) := by
    have heq : rhsN.length = mulInner.length + max ΦB_rhs.length Φfg.length :=
      length_reducedRhsProdNet ΦB_rhs Φfg hinB_rhs houtB_rhs hinfg houtfg
        (paraMapZ1 ε α β γ) (paraMapEps3Mul ε α β γ)
    have hle : rhsN.length ≤ mulInner.length + ΦB_rhs.length + Φfg.length := by rw [heq]; omega
    have hcast : (rhsN.length : ℝ) ≤
        (mulInner.length : ℝ) + (ΦB_rhs.length : ℝ) + (Φfg.length : ℝ) := by exact_mod_cast hle
    linarith [hinner_len]
  have hn2_add : 4 * ((nPOD : ℝ) ^ 2 + (nPOD : ℝ)) ≤ 8 * (nPOD : ℝ) ^ 2 := by linarith
  have hlen_sum_nn : 0 ≤ (invN.length : ℝ) + (rhsN.length : ℝ) := by positivity
  have h4term : 4 * ((nPOD : ℝ) ^ 2 + (nPOD : ℝ)) * ((invN.length : ℝ) + (rhsN.length : ℝ)) ≤
      8 * (nPOD : ℝ) ^ 2 * ((invN.length : ℝ) + (rhsN.length : ℝ)) :=
    mul_le_mul_of_nonneg_right hn2_add hlen_sum_nn
  let U₁ := (N : ℝ) * (nPOD : ℝ) ^ 2 * (x + lN)
  let U₂ := (nPOD : ℝ) ^ 2 * x * (ll + (nPOD : ℝ)) * (x + ln)
  let U₃ := (nPOD : ℝ) ^ 2 * ll * lN
  have hU₁_nn : 0 ≤ U₁ := by dsimp [U₁]; positivity
  have hU₂_nn : 0 ≤ U₂ := by dsimp [U₂]; positivity
  have hU₃_nn : 0 ≤ U₃ := by dsimp [U₃]; positivity
  have hD₁_pos := paraMapDepthC1_pos α β γ
  have hD₂_pos := paraMapDepthC2_pos (γ := γ) hβ hβα
  have hD₃_pos := paraMapDepthC3_pos α β γ
  have hP₂_pos := paraMapParamP2_pos (γ := γ) hβ hβα
  have hb_out : (nPOD : ℝ) ^ 2 * (x + ln) ≤ U₂ := by
    have h1 : 1 ≤ x * (ll + (nPOD : ℝ)) :=
      one_le_mul_of_one_le_of_one_le (by linarith) (by linarith)
    have h2 := mul_le_mul_of_nonneg_right h1 (show 0 ≤ (nPOD : ℝ) ^ 2 * (x + ln) by positivity)
    have heq : x * (ll + (nPOD : ℝ)) * ((nPOD : ℝ) ^ 2 * (x + ln)) = U₂ := by dsimp [U₂]; ring
    linarith
  have hb_in_nnz : (N : ℝ) * (nPOD : ℝ) * (x + lN) ≤ U₁ := by
    have h1 : (N : ℝ) * (nPOD : ℝ) ≤ (N : ℝ) * (nPOD : ℝ) ^ 2 :=
      mul_le_mul_of_nonneg_left hn_le_sq (by linarith)
    exact mul_le_mul_of_nonneg_right h1 (by linarith)
  have hb_inv_len1 : (nPOD : ℝ) ^ 2 * (ll * (x + ln)) ≤ U₂ := by
    have h1 : ll ≤ x * (ll + (nPOD : ℝ)) :=
      (by linarith : ll ≤ ll + (nPOD : ℝ)).trans
        (le_mul_of_one_le_left (by linarith) (by linarith))
    have h2 := mul_le_mul_of_nonneg_right h1 (show 0 ≤ (nPOD : ℝ) ^ 2 * (x + ln) by positivity)
    have heq1 : (nPOD : ℝ) ^ 2 * (ll * (x + ln)) = ll * ((nPOD : ℝ) ^ 2 * (x + ln)) := by ring
    have heq2 : x * (ll + (nPOD : ℝ)) * ((nPOD : ℝ) ^ 2 * (x + ln)) = U₂ := by dsimp [U₂]; ring
    linarith
  have hb_inv_len2 : (nPOD : ℝ) ^ 2 * lN ≤ U₃ := by
    have h1 : lN ≤ ll * lN := le_mul_of_one_le_left hlN_nn hll1.le
    exact (mul_le_mul_of_nonneg_left h1 (sq_nonneg (nPOD : ℝ))).trans_eq (by dsimp [U₃]; ring)
  have hb_rhs_len : (nPOD : ℝ) ^ 2 * (x + lN) ≤ U₁ := by
    have h1 : (nPOD : ℝ) ^ 2 ≤ (N : ℝ) * (nPOD : ℝ) ^ 2 :=
      le_mul_of_one_le_left (sq_nonneg (nPOD : ℝ)) hN_one
    exact mul_le_mul_of_nonneg_right h1 (by linarith)
  have hLB_rhs_nn : (0 : ℝ) ≤ (ΦB_rhs.length : ℝ) := Nat.cast_nonneg _
  have hLfg_nn : (0 : ℝ) ≤ (Φfg.length : ℝ) := Nat.cast_nonneg _
  have hLB_inv_nn : (0 : ℝ) ≤ (ΦB_inv.length : ℝ) := Nat.cast_nonneg _
  have hMB_rhs_nn : (0 : ℝ) ≤ (nnzCount ΦB_rhs : ℝ) := Nat.cast_nonneg _
  have hMfg_nn : (0 : ℝ) ≤ (nnzCount Φfg : ℝ) := Nat.cast_nonneg _
  have h8n2_Brhs : 8 * (nPOD : ℝ) ^ 2 * (ΦB_rhs.length : ℝ) ≤
      8 * (N : ℝ) * (nPOD : ℝ) * (ΦB_rhs.length : ℝ) := by
    have hm := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hn2_le_Nn (by norm_num : (0 : ℝ) ≤ 8)) hLB_rhs_nn
    linarith [show 8 * ((N : ℝ) * (nPOD : ℝ)) * (ΦB_rhs.length : ℝ) =
      8 * (N : ℝ) * (nPOD : ℝ) * (ΦB_rhs.length : ℝ) by ring]
  have h8n2_fg : 8 * (nPOD : ℝ) ^ 2 * (Φfg.length : ℝ) ≤
      8 * (N : ℝ) * (nPOD : ℝ) * (Φfg.length : ℝ) := by
    have hm := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hn2_le_Nn (by norm_num : (0 : ℝ) ≤ 8)) hLfg_nn
    linarith [show 8 * ((N : ℝ) * (nPOD : ℝ)) * (Φfg.length : ℝ) =
      8 * (N : ℝ) * (nPOD : ℝ) * (Φfg.length : ℝ) by ring]
  have h8n2_Binv : 8 * (nPOD : ℝ) ^ 2 * (ΦB_inv.length : ℝ) ≤
      16 * (nPOD : ℝ) ^ 2 * (ΦB_inv.length : ℝ) := by
    have hm : 0 ≤ (nPOD : ℝ) ^ 2 * (ΦB_inv.length : ℝ) := mul_nonneg (sq_nonneg _) hLB_inv_nn
    linarith [show 8 * (nPOD : ℝ) ^ 2 * (ΦB_inv.length : ℝ) =
      8 * ((nPOD : ℝ) ^ 2 * (ΦB_inv.length : ℝ)) by ring,
      show 16 * (nPOD : ℝ) ^ 2 * (ΦB_inv.length : ℝ) =
      16 * ((nPOD : ℝ) ^ 2 * (ΦB_inv.length : ℝ)) by ring]
  have hsum_len : 8 * (nPOD : ℝ) ^ 2 * ((invN.length : ℝ) + (rhsN.length : ℝ)) ≤
      8 * paraMapDepthC2 α β γ * U₂ + 8 * paraMapDepthC2 α β γ * U₃ +
        8 * paraMapDepthC3 α β γ * U₁ + 16 * (nPOD : ℝ) ^ 2 * (ΦB_inv.length : ℝ) +
        8 * (N : ℝ) * (nPOD : ℝ) * (ΦB_rhs.length : ℝ) +
        8 * (N : ℝ) * (nPOD : ℝ) * (Φfg.length : ℝ) := by
    change (invN.length : ℝ) ≤
      paraMapDepthC2 α β γ * ll * (x + ln) + paraMapDepthC2 α β γ * lN +
        (ΦB_inv.length : ℝ) at hinv_len
    have hsum1 := add_le_add hinv_len hrhs_len
    have hm := mul_le_mul_of_nonneg_left hsum1 (show 0 ≤ 8 * (nPOD : ℝ) ^ 2 by positivity)
    have hd2_1 : 8 * (nPOD : ℝ) ^ 2 * (paraMapDepthC2 α β γ * ll * (x + ln)) ≤
        8 * paraMapDepthC2 α β γ * U₂ := by
      calc 8 * (nPOD : ℝ) ^ 2 * (paraMapDepthC2 α β γ * ll * (x + ln))
          = 8 * paraMapDepthC2 α β γ * ((nPOD : ℝ) ^ 2 * (ll * (x + ln))) := by ring
        _ ≤ 8 * paraMapDepthC2 α β γ * U₂ := mul_le_mul_of_nonneg_left hb_inv_len1 (by positivity)
    have hd2_2 : 8 * (nPOD : ℝ) ^ 2 * (paraMapDepthC2 α β γ * lN) ≤
        8 * paraMapDepthC2 α β γ * U₃ := by
      calc 8 * (nPOD : ℝ) ^ 2 * (paraMapDepthC2 α β γ * lN)
          = 8 * paraMapDepthC2 α β γ * ((nPOD : ℝ) ^ 2 * lN) := by ring
        _ ≤ 8 * paraMapDepthC2 α β γ * U₃ := mul_le_mul_of_nonneg_left hb_inv_len2 (by positivity)
    have hd3 : 8 * (nPOD : ℝ) ^ 2 * (paraMapDepthC3 α β γ * (x + lN)) ≤
        8 * paraMapDepthC3 α β γ * U₁ := by
      calc 8 * (nPOD : ℝ) ^ 2 * (paraMapDepthC3 α β γ * (x + lN))
          = 8 * paraMapDepthC3 α β γ * ((nPOD : ℝ) ^ 2 * (x + lN)) := by ring
        _ ≤ 8 * paraMapDepthC3 α β γ * U₁ := mul_le_mul_of_nonneg_left hb_rhs_len (by positivity)
    linarith [hm, hd2_1, hd2_2, hd3, h8n2_Brhs, h8n2_fg, h8n2_Binv]
  have h2out : 2 * (nnzCount mulOuter : ℝ) ≤ 2 * paraMapDepthC1 α β γ * U₂ := by
    calc 2 * (nnzCount mulOuter : ℝ)
        ≤ 2 * (paraMapDepthC1 α β γ * (nPOD : ℝ) ^ 2 * (x + ln)) :=
          mul_le_mul_of_nonneg_left houter_nnz (by norm_num)
      _ = 2 * paraMapDepthC1 α β γ * ((nPOD : ℝ) ^ 2 * (x + ln)) := by ring
      _ ≤ 2 * paraMapDepthC1 α β γ * U₂ := mul_le_mul_of_nonneg_left hb_out (by positivity)
  have h2rhs : 2 * (nnzCount rhsN : ℝ) ≤
      4 * paraMapDepthC3 α β γ * U₁ + 4 * (nnzCount ΦB_rhs : ℝ) + 4 * (nnzCount Φfg : ℝ) +
        16 * (N : ℝ) * (nPOD : ℝ) * (ΦB_rhs.length : ℝ) +
        16 * (N : ℝ) * (nPOD : ℝ) * (Φfg.length : ℝ) := by
    have h4in : 4 * (nnzCount mulInner : ℝ) ≤ 4 * paraMapDepthC3 α β γ * U₁ := by
      calc 4 * (nnzCount mulInner : ℝ)
          ≤ 4 * (paraMapDepthC3 α β γ * (N : ℝ) * (nPOD : ℝ) * (x + lN)) :=
            mul_le_mul_of_nonneg_left hinner_nnz (by norm_num)
        _ = 4 * paraMapDepthC3 α β γ * ((N : ℝ) * (nPOD : ℝ) * (x + lN)) := by ring
        _ ≤ 4 * paraMapDepthC3 α β γ * U₁ := mul_le_mul_of_nonneg_left hb_in_nnz (by positivity)
    linarith [hrhs_nnz, h4in]
  have h2inv : 2 * (nnzCount invN : ℝ) ≤
      2 * paraMapParamP2 α β γ * U₂ + 2 * paraMapParamP2 α β γ * U₁ +
        8 * (nnzCount ΦB_inv : ℝ) := by
    have hU₂_eq : paraMapParamP2 α β γ * (nPOD : ℝ) ^ 2 * x * (ll + (nPOD : ℝ)) * (x + ln) =
        paraMapParamP2 α β γ * U₂ := by dsimp [U₂]; ring
    have hU₁_eq : paraMapParamP2 α β γ * (N : ℝ) * (nPOD : ℝ) ^ 2 * (x + lN) =
        paraMapParamP2 α β γ * U₁ := by dsimp [U₁]; ring
    change (nnzCount invN : ℝ) ≤
      paraMapParamP2 α β γ * (nPOD : ℝ) ^ 2 * x * (ll + (nPOD : ℝ)) * (x + ln) +
        paraMapParamP2 α β γ * (N : ℝ) * (nPOD : ℝ) ^ 2 * (x + lN) +
        4 * (nnzCount ΦB_inv : ℝ) at hinv_nnz
    linarith [hinv_nnz, hU₂_eq, hU₁_eq]
  have hcU₁ : (2 * paraMapParamP2 α β γ + 12 * paraMapDepthC3 α β γ) * U₁ ≤
      cParaParam α β γ * U₁ :=
    mul_le_mul_of_nonneg_right (by rw [cParaParam]; linarith) hU₁_nn
  have hcU₂ : (2 * paraMapDepthC1 α β γ + 2 * paraMapParamP2 α β γ +
        8 * paraMapDepthC2 α β γ) * U₂ ≤ cParaParam α β γ * U₂ :=
    mul_le_mul_of_nonneg_right (by rw [cParaParam]; linarith) hU₂_nn
  have hcU₃ : (8 * paraMapDepthC2 α β γ) * U₃ ≤ cParaParam α β γ * U₃ :=
    mul_le_mul_of_nonneg_right (by rw [cParaParam]; linarith) hU₃_nn
  have hNRn_nn : 0 ≤ (N : ℝ) * (nPOD : ℝ) := mul_nonneg (by linarith) (by linarith)
  have h24_80_B : 24 * (N : ℝ) * (nPOD : ℝ) * (ΦB_rhs.length : ℝ) ≤
      80 * (N : ℝ) * (nPOD : ℝ) * (ΦB_rhs.length : ℝ) := by
    have hm : 0 ≤ (N : ℝ) * (nPOD : ℝ) * (ΦB_rhs.length : ℝ) := mul_nonneg hNRn_nn hLB_rhs_nn
    linarith [show 24 * (N : ℝ) * (nPOD : ℝ) * (ΦB_rhs.length : ℝ) =
      24 * ((N : ℝ) * (nPOD : ℝ) * (ΦB_rhs.length : ℝ)) by ring,
      show 80 * (N : ℝ) * (nPOD : ℝ) * (ΦB_rhs.length : ℝ) =
      80 * ((N : ℝ) * (nPOD : ℝ) * (ΦB_rhs.length : ℝ)) by ring]
  have h24_80_fg : 24 * (N : ℝ) * (nPOD : ℝ) * (Φfg.length : ℝ) ≤
      80 * (N : ℝ) * (nPOD : ℝ) * (Φfg.length : ℝ) := by
    have hm : 0 ≤ (N : ℝ) * (nPOD : ℝ) * (Φfg.length : ℝ) := mul_nonneg hNRn_nn hLfg_nn
    linarith [show 24 * (N : ℝ) * (nPOD : ℝ) * (Φfg.length : ℝ) =
      24 * ((N : ℝ) * (nPOD : ℝ) * (Φfg.length : ℝ)) by ring,
      show 80 * (N : ℝ) * (nPOD : ℝ) * (Φfg.length : ℝ) =
      80 * ((N : ℝ) * (nPOD : ℝ) * (Φfg.length : ℝ)) by ring]
  have hrhs_goal : cParaParam α β γ * U₁ + cParaParam α β γ * U₂ + cParaParam α β γ * U₃ =
      cParaParam α β γ * (N : ℝ) * (nPOD : ℝ) ^ 2 * (x + lN) +
        cParaParam α β γ * (nPOD : ℝ) ^ 2 * x * (ll + (nPOD : ℝ)) * (x + ln) +
        cParaParam α β γ * (nPOD : ℝ) ^ 2 * ll * lN := by
    dsimp [U₁, U₂, U₃]; ring
  change (nnzCount (parametricMapNet ΦB_inv ΦB_rhs Φfg hinB_inv houtB_inv hinB_rhs houtB_rhs
      hinfg houtfg α β γ ε) : ℝ) ≤
    cParaParam α β γ * (N : ℝ) * (nPOD : ℝ) ^ 2 * (x + lN) +
      cParaParam α β γ * (nPOD : ℝ) ^ 2 * x * (ll + (nPOD : ℝ)) * (x + ln) +
      cParaParam α β γ * (nPOD : ℝ) ^ 2 * ll * lN +
      16 * (nnzCount ΦB_rhs : ℝ) + 16 * (nnzCount Φfg : ℝ) + 8 * (nnzCount ΦB_inv : ℝ) +
      80 * (N : ℝ) * (nPOD : ℝ) * (ΦB_rhs.length : ℝ) +
      80 * (N : ℝ) * (nPOD : ℝ) * (Φfg.length : ℝ) +
      16 * (nPOD : ℝ) ^ 2 * (ΦB_inv.length : ℝ)
  linarith [hraw, h4term, hsum_len, h2out, h2rhs, h2inv, hcU₁, hcU₂, hcU₃,
    hMB_rhs_nn, hMfg_nn, h24_80_B, h24_80_fg, hrhs_goal]

/-! ### 3. Basis-Uniform Existence Theorems (Proposition 3 and Theorem 1) -/

/-- **Uniform Reduced Gram Inversion Theorem (`prop: inv BTB`)**: there exist positive constants
$C_L^B, C_M^B > 0$ depending **only** on $(\alpha, \beta)$ — uniformly across all parameter
dimensions $p$, discrete sizes $N$, reduced dimensions $n_{\mathrm{POD}} \ge 1$, nonempty parameter
domains $\mathcal{D} \subseteq \mathbb{R}^p$, full-order operators $A(\mu)$, and families of reduced
bases $\mathcal{V} \subseteq \mathbb{R}^{N \times n_{\mathrm{POD}}}$ — such that under Assumption 1
($\sigma(B_\mu^T B_\mu) \subseteq [\beta^2, \alpha^2]$ for $B_\mu = A(\mu) V$) and Assumption 2, for
every $V \in \mathcal{V}$ and every $\varepsilon \in (0, 1/4)$, there exists a ReLU neural network
approximating $\mu \mapsto (B_\mu^T B_\mu)^{-1}$ on $\mathcal{D}$ within spectral-norm error
$\varepsilon$ with Proposition 3's depth and nonzero parameter bounds. -/
theorem exists_reluNet_invGram_uniform {α β : ℝ} (hβ : 0 < β) (hβα : β < α) :
    ∃ (CLB CMB : ℝ), 0 < CLB ∧ 0 < CMB ∧
      ∀ {p N nPOD : ℕ} (_hnPOD : 1 ≤ nPOD)
        (D : Set (EuclideanSpace ℝ (Fin p))) (_hD : D.Nonempty)
        (VSet : Set (Matrix (Fin N) (Fin nPOD) ℝ))
        (A : EuclideanSpace ℝ (Fin p) → Matrix (Fin N) (Fin N) ℝ)
        (LB MB : Matrix (Fin N) (Fin nPOD) ℝ → ℝ → ℕ),
        (∀ V ∈ VSet, ∀ μ ∈ D,
          spectrum ℝ ((reducedMatrix A V μ)ᵀ * reducedMatrix A V μ) ⊆ Set.Icc (β ^ 2) (α ^ 2)) →
        (∀ V ∈ VSet, ∀ η > 0, ∃ (ΦB : NeuralNetwork.ANN) (hinB : ΦB.inDim = p)
          (houtB : ΦB.outDim = N * nPOD), ΦB.length ≤ LB V η ∧ nnzCount ΦB ≤ MB V η ∧
          ∀ μ ∈ D, ‖reducedMatrix A V μ - matrVec (realizeReluAt ΦB hinB houtB μ)‖ ≤ η) →
        ∀ V ∈ VSet, ∀ {ε : ℝ}, ε ∈ Set.Ioo (0 : ℝ) (1 / 4) →
          ∃ (Φ : NeuralNetwork.ANN) (hin : Φ.inDim = p) (hout : Φ.outDim = nPOD * nPOD),
            (∀ μ ∈ D,
              ‖((reducedMatrix A V μ)ᵀ * reducedMatrix A V μ)⁻¹ -
                  matrVec (realizeReluAt Φ hin hout μ)‖ ≤ ε) ∧
            (Φ.length : ℝ) ≤
              CLB * Real.logb 2 (Real.logb 2 (1 / ε)) *
                (Real.logb 2 (1 / ε) + Real.logb 2 (nPOD : ℝ)) +
              CLB * Real.logb 2 (N : ℝ) + (LB V (invGramEps1 ε α β) : ℝ) ∧
            (nnzCount Φ : ℝ) ≤
              CMB * (nPOD : ℝ) ^ 2 * Real.logb 2 (1 / ε) *
                (Real.logb 2 (Real.logb 2 (1 / ε)) + (nPOD : ℝ)) *
                (Real.logb 2 (1 / ε) + Real.logb 2 (nPOD : ℝ)) +
              CMB * (N : ℝ) * (nPOD : ℝ) ^ 2 * (Real.logb 2 (1 / ε) + Real.logb 2 (N : ℝ)) +
              8 * (MB V (invGramEps1 ε α β) : ℝ) := by
  refine ⟨cInvGramDepth α β, cInvGramParam α β, cInvGramDepth_pos hβ hβα,
    cInvGramParam_pos hβ hβα, ?_⟩
  intro p N nPOD hnPOD D ⟨μ₀, hμ₀⟩ VSet A LB MB hSpec hApproxB V hV ε hε
  have hα : 0 < α := hβ.trans hβα
  have hnPOD_le : nPOD ≤ N := le_of_spectrum_subset hβ (hSpec V hV μ₀ hμ₀)
  have hN : 1 ≤ N := hnPOD.trans hnPOD_le
  obtain ⟨ΦB, hinB, houtB, hLB, hMB, herrB⟩ :=
    hApproxB V hV (invGramEps1 ε α β) (invGramEps1_pos hε.1 hα hβ)
  refine ⟨invGramNet ΦB hinB houtB α β ε,
    inDim_invGramNet ΦB hinB houtB α β ε,
    outDim_invGramNet ΦB hinB houtB α β ε,
    opNorm_inv_gram_sub_invGramNet_le hβ hβα hε.1 hnPOD hN (hSpec V hV) ΦB hinB houtB herrB,
    ?_, ?_⟩
  · have hlen := length_invGramNet_le ΦB hinB houtB hβ hβα hε.1 hε.2 hnPOD hnPOD_le
    have hLB' : (ΦB.length : ℝ) ≤ (LB V (invGramEps1 ε α β) : ℝ) := by exact_mod_cast hLB
    linarith
  · have hnnz := nnzCount_invGramNet_prop_le ΦB hinB houtB hβ hβα hε.1 hε.2 hnPOD hnPOD_le
    have hMB' : (nnzCount ΦB : ℝ) ≤ (MB V (invGramEps1 ε α β) : ℝ) := by exact_mod_cast hMB
    linarith

/-- **Theorem 1 (`main theorem: approximate parametric map`) for a reduced operator map $B_\mu$**:
suppose $B_\mu \in \mathbb{R}^{N \times n_{\mathrm{POD}}}$ and $[\mathbf{f}(\mu); \mathbf{g}(\mu)]
\in \mathbb{R}^N$ satisfy $\sigma(B_\mu^T B_\mu) \subseteq [\beta^2, \alpha^2]$ ($0 < \beta <
\alpha$) and $\|[\mathbf{f}(\mu); \mathbf{g}(\mu)]\|_2 \le \gamma$ ($\gamma > 0$) on a nonempty
domain $\mathcal{D} \subseteq \mathbb{R}^p$, and are approximable by ReLU neural networks of
complexity $(L_B, M_B)$ and $(L_{\mathbf{fg}}, M_{\mathbf{fg}})$. Then there exist positive
constants $C_L^{\mathbf{c}}, C_M^{\mathbf{c}} > 0$ (`cParaDepth α β γ` and `cParaParam α β γ`,
depending only on $\alpha, \beta, \gamma$) such that for every $\varepsilon \in (0, 1/4)$, there
exists a ReLU neural network $\Phi_{\mathrm{para}; \varepsilon}$ of input dimension $p$ and output
dimension $n_{\mathrm{POD}}$ approximating $\mathbf{c}(\mu) = (B_\mu^T B_\mu)^{-1} B_\mu^T
[\mathbf{f}(\mu); \mathbf{g}(\mu)]$ within Euclidean error $\varepsilon$ on $\mathcal{D}$ with
Theorem 1's depth and $\ell_0$ parameter bounds. -/
theorem exists_reluNet_parametricMap {p N nPOD : ℕ}
    (D : Set (EuclideanSpace ℝ (Fin p))) (hD : D.Nonempty)
    (B : EuclideanSpace ℝ (Fin p) → Matrix (Fin N) (Fin nPOD) ℝ)
    (fg : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin N))
    {α β γ : ℝ} (hβ : 0 < β) (hβα : β < α) (hγ : 0 < γ) (hnPOD : 1 ≤ nPOD)
    (hSpec : ∀ μ ∈ D, spectrum ℝ ((B μ)ᵀ * B μ) ⊆ Set.Icc (β ^ 2) (α ^ 2))
    (hfg_bd : ∀ μ ∈ D, ‖fg μ‖ ≤ γ)
    (LB MB Lfg Mfg : ℝ → ℕ)
    (hApproxB : ∀ η > 0, ∃ (ΦB : NeuralNetwork.ANN) (hinB : ΦB.inDim = p)
      (houtB : ΦB.outDim = N * nPOD), ΦB.length ≤ LB η ∧ nnzCount ΦB ≤ MB η ∧
      ∀ μ ∈ D, ‖B μ - matrVec (realizeReluAt ΦB hinB houtB μ)‖ ≤ η)
    (hApproxfg : ∀ η > 0, ∃ (Φfg : NeuralNetwork.ANN) (hinfg : Φfg.inDim = p)
      (houtfg : Φfg.outDim = N), Φfg.length ≤ Lfg η ∧ nnzCount Φfg ≤ Mfg η ∧
      ∀ μ ∈ D, ‖fg μ - realizeReluAt Φfg hinfg houtfg μ‖ ≤ η) :
    ∃ (CLc CMc : ℝ), 0 < CLc ∧ 0 < CMc ∧
      ∀ {ε : ℝ}, ε ∈ Set.Ioo (0 : ℝ) (1 / 4) →
        ∃ (Φ : NeuralNetwork.ANN) (hin : Φ.inDim = p) (hout : Φ.outDim = nPOD),
          (∀ μ ∈ D, ‖parametricCoeff (B μ) (fg μ) - realizeReluAt Φ hin hout μ‖ ≤ ε) ∧
          (Φ.length : ℝ) ≤
            CLc * Real.logb 2 (Real.logb 2 (1 / ε)) *
              (Real.logb 2 (1 / ε) + Real.logb 2 (nPOD : ℝ)) +
            CLc * Real.logb 2 (N : ℝ) +
            (LB (paraMapEps3 ε α β γ) : ℝ) + (LB (paraMapEps1 ε α β γ) : ℝ) +
            (Lfg (paraMapEps2 ε α β γ) : ℝ) ∧
          (nnzCount Φ : ℝ) ≤
            CMc * (N : ℝ) * (nPOD : ℝ) ^ 2 * (Real.logb 2 (1 / ε) + Real.logb 2 (N : ℝ)) +
            CMc * (nPOD : ℝ) ^ 2 * Real.logb 2 (1 / ε) *
              (Real.logb 2 (Real.logb 2 (1 / ε)) + (nPOD : ℝ)) *
              (Real.logb 2 (1 / ε) + Real.logb 2 (nPOD : ℝ)) +
            CMc * (nPOD : ℝ) ^ 2 * Real.logb 2 (Real.logb 2 (1 / ε)) * Real.logb 2 (N : ℝ) +
            16 * (MB (paraMapEps1 ε α β γ) : ℝ) + 16 * (Mfg (paraMapEps2 ε α β γ) : ℝ) +
            8 * (MB (paraMapEps3 ε α β γ) : ℝ) +
            80 * (N : ℝ) * (nPOD : ℝ) * (LB (paraMapEps1 ε α β γ) : ℝ) +
            80 * (N : ℝ) * (nPOD : ℝ) * (Lfg (paraMapEps2 ε α β γ) : ℝ) +
            16 * (nPOD : ℝ) ^ 2 * (LB (paraMapEps3 ε α β γ) : ℝ) := by
  obtain ⟨μ₀, hμ₀⟩ := hD
  have hnPOD_le : nPOD ≤ N := le_of_spectrum_subset hβ (hSpec μ₀ hμ₀)
  have hN : 1 ≤ N := hnPOD.trans hnPOD_le
  have hα : 0 < α := hβ.trans hβα
  refine ⟨cParaDepth α β γ, cParaParam α β γ,
    cParaDepth_pos hβ hβα, cParaParam_pos hβ hβα, fun {ε} hε ↦ ?_⟩
  obtain ⟨ΦB_inv, hinB_inv, houtB_inv, hLB_inv, hMB_inv, herrB_inv⟩ :=
    hApproxB (paraMapEps3 ε α β γ) (paraMapEps3_pos hε.1 hα hβ hγ)
  obtain ⟨ΦB_rhs, hinB_rhs, houtB_rhs, hLB_rhs, hMB_rhs, herrB_rhs⟩ :=
    hApproxB (paraMapEps1 ε α β γ) (paraMapEps1_pos hε.1 hα hβ hγ)
  obtain ⟨Φfg, hinfg, houtfg, hLfg, hMfg, herrfg⟩ :=
    hApproxfg (paraMapEps2 ε α β γ) (paraMapEps2_pos hε.1 hα hβ hγ)
  refine ⟨parametricMapNet ΦB_inv ΦB_rhs Φfg hinB_inv houtB_inv hinB_rhs houtB_rhs hinfg houtfg
      α β γ ε,
    inDim_parametricMapNet _ _ _ _ _ _ _ _ _ _ _ _ _,
    outDim_parametricMapNet _ _ _ _ _ _ _ _ _ _ _ _ _,
    norm_parametricCoeff_sub_parametricMapNet_le hβ hβα hγ hε.1 hnPOD hN hSpec hfg_bd
      ΦB_inv ΦB_rhs Φfg hinB_inv houtB_inv hinB_rhs houtB_rhs hinfg houtfg
      herrB_inv herrB_rhs herrfg, ?_, ?_⟩
  · have hlen := length_parametricMapNet_le ΦB_inv ΦB_rhs Φfg hinB_inv houtB_inv hinB_rhs
      houtB_rhs hinfg houtfg hβ hβα hγ hε.1 hε.2 hnPOD hnPOD_le
    have h1 : (ΦB_inv.length : ℝ) ≤ (LB (paraMapEps3 ε α β γ) : ℝ) := by exact_mod_cast hLB_inv
    have h2 : (ΦB_rhs.length : ℝ) ≤ (LB (paraMapEps1 ε α β γ) : ℝ) := by exact_mod_cast hLB_rhs
    have h3 : (Φfg.length : ℝ) ≤ (Lfg (paraMapEps2 ε α β γ) : ℝ) := by exact_mod_cast hLfg
    linarith
  · have hnnz := nnzCount_parametricMapNet_le ΦB_inv ΦB_rhs Φfg hinB_inv houtB_inv hinB_rhs
      houtB_rhs hinfg houtfg hβ hβα hγ hε.1 hε.2 hnPOD hnPOD_le
    have hm1 : (nnzCount ΦB_rhs : ℝ) ≤ (MB (paraMapEps1 ε α β γ) : ℝ) := by exact_mod_cast hMB_rhs
    have hm2 : (nnzCount Φfg : ℝ) ≤ (Mfg (paraMapEps2 ε α β γ) : ℝ) := by exact_mod_cast hMfg
    have hm3 : (nnzCount ΦB_inv : ℝ) ≤ (MB (paraMapEps3 ε α β γ) : ℝ) := by exact_mod_cast hMB_inv
    have hl1 : (ΦB_rhs.length : ℝ) ≤ (LB (paraMapEps1 ε α β γ) : ℝ) := by exact_mod_cast hLB_rhs
    have hl2 : (Φfg.length : ℝ) ≤ (Lfg (paraMapEps2 ε α β γ) : ℝ) := by exact_mod_cast hLfg
    have hl3 : (ΦB_inv.length : ℝ) ≤ (LB (paraMapEps3 ε α β γ) : ℝ) := by exact_mod_cast hLB_inv
    have hNRn : 0 ≤ (N : ℝ) * (nPOD : ℝ) := by positivity
    have hn2 : 0 ≤ (nPOD : ℝ) ^ 2 := sq_nonneg _
    have h80_1 : 80 * (N : ℝ) * (nPOD : ℝ) * (ΦB_rhs.length : ℝ) ≤
        80 * (N : ℝ) * (nPOD : ℝ) * (LB (paraMapEps1 ε α β γ) : ℝ) := by nlinarith
    have h80_2 : 80 * (N : ℝ) * (nPOD : ℝ) * (Φfg.length : ℝ) ≤
        80 * (N : ℝ) * (nPOD : ℝ) * (Lfg (paraMapEps2 ε α β γ) : ℝ) := by nlinarith
    have h16_3 : 16 * (nPOD : ℝ) ^ 2 * (ΦB_inv.length : ℝ) ≤
        16 * (nPOD : ℝ) ^ 2 * (LB (paraMapEps3 ε α β γ) : ℝ) := by nlinarith
    linarith

/-- **Uniform Parametric Map Approximation Theorem (`main theorem: approximate parametric map`)**:
there exist positive constants $C_L^{\mathbf{c}}, C_M^{\mathbf{c}} > 0$ depending **only** on
$(\alpha, \beta, \gamma)$ — syntactically independent of $p, N, n_{\mathrm{POD}}, \mathcal{D}, A,
\mathbf{fg}, V, \varepsilon$ — such that under Assumptions 1, 2, and 3 for $B_\mu = A(\mu) V$ across
any family of reduced bases $\mathcal{V} \subseteq \mathbb{R}^{N \times n_{\mathrm{POD}}}$ (in
particular $\mathcal{W}_{n_{\mathrm{POD}}}$), for every $V \in \mathcal{V}$ and every
$\varepsilon \in (0, 1/4)$, there exists a ReLU neural network $\Phi_{\mathrm{para}; \varepsilon}$
approximating $\mu \mapsto \mathbf{c}(\mu) = (B_\mu^T B_\mu)^{-1} B_\mu^T [\mathbf{f}(\mu);
\mathbf{g}(\mu)]$ within Euclidean error $\varepsilon$ uniformly on $\mathcal{D}$, with depth and
nonzero parameter count satisfying Theorem 1's exact complexity bounds. -/
theorem exists_reluNet_parametricMap_uniform {α β γ : ℝ}
    (hβ : 0 < β) (hβα : β < α) (hγ : 0 < γ) :
    ∃ (CLc CMc : ℝ), 0 < CLc ∧ 0 < CMc ∧
      ∀ {p N nPOD : ℕ} (_hnPOD : 1 ≤ nPOD)
        (D : Set (EuclideanSpace ℝ (Fin p))) (_hD : D.Nonempty)
        (VSet : Set (Matrix (Fin N) (Fin nPOD) ℝ))
        (A : EuclideanSpace ℝ (Fin p) → Matrix (Fin N) (Fin N) ℝ)
        (fg : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin N))
        (LB MB : Matrix (Fin N) (Fin nPOD) ℝ → ℝ → ℕ)
        (Lfg Mfg : ℝ → ℕ),
        (∀ V ∈ VSet, ∀ μ ∈ D,
          spectrum ℝ ((reducedMatrix A V μ)ᵀ * reducedMatrix A V μ) ⊆ Set.Icc (β ^ 2) (α ^ 2)) →
        (∀ μ ∈ D, ‖fg μ‖ ≤ γ) →
        (∀ V ∈ VSet, ∀ η > 0, ∃ (ΦB : NeuralNetwork.ANN) (hinB : ΦB.inDim = p)
          (houtB : ΦB.outDim = N * nPOD), ΦB.length ≤ LB V η ∧ nnzCount ΦB ≤ MB V η ∧
          ∀ μ ∈ D, ‖reducedMatrix A V μ - matrVec (realizeReluAt ΦB hinB houtB μ)‖ ≤ η) →
        (∀ η > 0, ∃ (Φfg : NeuralNetwork.ANN) (hinfg : Φfg.inDim = p)
          (houtfg : Φfg.outDim = N), Φfg.length ≤ Lfg η ∧ nnzCount Φfg ≤ Mfg η ∧
          ∀ μ ∈ D, ‖fg μ - realizeReluAt Φfg hinfg houtfg μ‖ ≤ η) →
        ∀ V ∈ VSet, ∀ {ε : ℝ}, ε ∈ Set.Ioo (0 : ℝ) (1 / 4) →
          ∃ (Φ : NeuralNetwork.ANN) (hin : Φ.inDim = p) (hout : Φ.outDim = nPOD),
            (∀ μ ∈ D,
              ‖parametricCoeff (reducedMatrix A V μ) (fg μ) - realizeReluAt Φ hin hout μ‖ ≤ ε) ∧
            (Φ.length : ℝ) ≤
              CLc * Real.logb 2 (Real.logb 2 (1 / ε)) *
                (Real.logb 2 (1 / ε) + Real.logb 2 (nPOD : ℝ)) +
              CLc * Real.logb 2 (N : ℝ) +
              (LB V (paraMapEps3 ε α β γ) : ℝ) + (LB V (paraMapEps1 ε α β γ) : ℝ) +
              (Lfg (paraMapEps2 ε α β γ) : ℝ) ∧
            (nnzCount Φ : ℝ) ≤
              CMc * (N : ℝ) * (nPOD : ℝ) ^ 2 * (Real.logb 2 (1 / ε) + Real.logb 2 (N : ℝ)) +
              CMc * (nPOD : ℝ) ^ 2 * Real.logb 2 (1 / ε) *
                (Real.logb 2 (Real.logb 2 (1 / ε)) + (nPOD : ℝ)) *
                (Real.logb 2 (1 / ε) + Real.logb 2 (nPOD : ℝ)) +
              CMc * (nPOD : ℝ) ^ 2 * Real.logb 2 (Real.logb 2 (1 / ε)) * Real.logb 2 (N : ℝ) +
              16 * (MB V (paraMapEps1 ε α β γ) : ℝ) + 16 * (Mfg (paraMapEps2 ε α β γ) : ℝ) +
              8 * (MB V (paraMapEps3 ε α β γ) : ℝ) +
              80 * (N : ℝ) * (nPOD : ℝ) * (LB V (paraMapEps1 ε α β γ) : ℝ) +
              80 * (N : ℝ) * (nPOD : ℝ) * (Lfg (paraMapEps2 ε α β γ) : ℝ) +
              16 * (nPOD : ℝ) ^ 2 * (LB V (paraMapEps3 ε α β γ) : ℝ) := by
  refine ⟨cParaDepth α β γ, cParaParam α β γ, cParaDepth_pos hβ hβα, cParaParam_pos hβ hβα, ?_⟩
  intro p N nPOD hnPOD D ⟨μ₀, hμ₀⟩ VSet A fg LB MB Lfg Mfg hSpec hfg_bd hApproxB hApproxfg V hV ε hε
  have hnPOD_le : nPOD ≤ N := le_of_spectrum_subset hβ (hSpec V hV μ₀ hμ₀)
  have hN : 1 ≤ N := hnPOD.trans hnPOD_le
  have hα : 0 < α := hβ.trans hβα
  obtain ⟨ΦB_inv, hinB_inv, houtB_inv, hLB_inv, hMB_inv, herrB_inv⟩ :=
    hApproxB V hV (paraMapEps3 ε α β γ) (paraMapEps3_pos hε.1 hα hβ hγ)
  obtain ⟨ΦB_rhs, hinB_rhs, houtB_rhs, hLB_rhs, hMB_rhs, herrB_rhs⟩ :=
    hApproxB V hV (paraMapEps1 ε α β γ) (paraMapEps1_pos hε.1 hα hβ hγ)
  obtain ⟨Φfg, hinfg, houtfg, hLfg, hMfg, herrfg⟩ :=
    hApproxfg (paraMapEps2 ε α β γ) (paraMapEps2_pos hε.1 hα hβ hγ)
  refine ⟨parametricMapNet ΦB_inv ΦB_rhs Φfg hinB_inv houtB_inv hinB_rhs houtB_rhs hinfg houtfg
      α β γ ε,
    inDim_parametricMapNet _ _ _ _ _ _ _ _ _ _ _ _ _,
    outDim_parametricMapNet _ _ _ _ _ _ _ _ _ _ _ _ _,
    norm_parametricCoeff_sub_parametricMapNet_le hβ hβα hγ hε.1 hnPOD hN (hSpec V hV) hfg_bd
      ΦB_inv ΦB_rhs Φfg hinB_inv houtB_inv hinB_rhs houtB_rhs hinfg houtfg
      herrB_inv herrB_rhs herrfg, ?_, ?_⟩
  · have hlen := length_parametricMapNet_le ΦB_inv ΦB_rhs Φfg hinB_inv houtB_inv hinB_rhs
      houtB_rhs hinfg houtfg hβ hβα hγ hε.1 hε.2 hnPOD hnPOD_le
    have h1 : (ΦB_inv.length : ℝ) ≤ (LB V (paraMapEps3 ε α β γ) : ℝ) := by exact_mod_cast hLB_inv
    have h2 : (ΦB_rhs.length : ℝ) ≤ (LB V (paraMapEps1 ε α β γ) : ℝ) := by exact_mod_cast hLB_rhs
    have h3 : (Φfg.length : ℝ) ≤ (Lfg (paraMapEps2 ε α β γ) : ℝ) := by exact_mod_cast hLfg
    linarith
  · have hnnz := nnzCount_parametricMapNet_le ΦB_inv ΦB_rhs Φfg hinB_inv houtB_inv hinB_rhs
      houtB_rhs hinfg houtfg hβ hβα hγ hε.1 hε.2 hnPOD hnPOD_le
    have hm1 : (nnzCount ΦB_rhs : ℝ) ≤ (MB V (paraMapEps1 ε α β γ) : ℝ) := by
      exact_mod_cast hMB_rhs
    have hm2 : (nnzCount Φfg : ℝ) ≤ (Mfg (paraMapEps2 ε α β γ) : ℝ) := by exact_mod_cast hMfg
    have hm3 : (nnzCount ΦB_inv : ℝ) ≤ (MB V (paraMapEps3 ε α β γ) : ℝ) := by
      exact_mod_cast hMB_inv
    have hl1 : (ΦB_rhs.length : ℝ) ≤ (LB V (paraMapEps1 ε α β γ) : ℝ) := by exact_mod_cast hLB_rhs
    have hl2 : (Φfg.length : ℝ) ≤ (Lfg (paraMapEps2 ε α β γ) : ℝ) := by exact_mod_cast hLfg
    have hl3 : (ΦB_inv.length : ℝ) ≤ (LB V (paraMapEps3 ε α β γ) : ℝ) := by exact_mod_cast hLB_inv
    have hNRn : 0 ≤ (N : ℝ) * (nPOD : ℝ) := by positivity
    have hn2 : 0 ≤ (nPOD : ℝ) ^ 2 := sq_nonneg _
    have h80_1 : 80 * (N : ℝ) * (nPOD : ℝ) * (ΦB_rhs.length : ℝ) ≤
        80 * (N : ℝ) * (nPOD : ℝ) * (LB V (paraMapEps1 ε α β γ) : ℝ) := by nlinarith
    have h80_2 : 80 * (N : ℝ) * (nPOD : ℝ) * (Φfg.length : ℝ) ≤
        80 * (N : ℝ) * (nPOD : ℝ) * (Lfg (paraMapEps2 ε α β γ) : ℝ) := by nlinarith
    have h16_3 : 16 * (nPOD : ℝ) ^ 2 * (ΦB_inv.length : ℝ) ≤
        16 * (nPOD : ℝ) ^ 2 * (LB V (paraMapEps3 ε α β γ) : ℝ) := by nlinarith
    linarith

end Papers.arxiv_2404_06834
