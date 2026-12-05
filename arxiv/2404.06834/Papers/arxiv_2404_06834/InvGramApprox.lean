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

public import Papers.arxiv_2404_06834.MatrixInverse
public import Papers.arxiv_2404_06834.ReducedOperatorSpectrum

/-!
# Reduced Gram Matrix Inversion Network (Proposition 3) and Logarithmic Complexity Helpers

This module formalizes Section 4.2's reduced Gram-matrix inversion ReLU network construction
(Proposition 3, `prop: inv BTB`) together with logarithmic iteration-level bounds used by the
parametric map approximation theorem under standard Lean axioms:

1. **Logarithmic Iteration-Level Helpers**: explicit bounds on `invIterLevel`,
   $2^{\mathrm{invIterLevel}}$, and $\log_2(1/\eta)$ for rescaled tolerances in terms of
   $\log_2(1/\varepsilon)$ and $\log_2(\log_2(1/\varepsilon))$ on $\varepsilon \in (0, 1/4)$.
2. **Reduced Gram Product & Inversion Network**: `gramProdNet` approximating $\mu \mapsto B_\mu^T
   B_\mu$, affine-rescaled residual `oneSubScaledGramNet` approximating $\mu \mapsto
   I_{n_{\mathrm{POD}}} - \lambda B_\mu^T B_\mu$, and `invGramNet` approximating $\mu \mapsto
   (B_\mu^T B_\mu)^{-1}$ on $\mathcal{D}$ within spectral-norm error $\varepsilon$.
3. **Depth, $\ell_0$ Parameter Bounds, and Proposition 3**: universal constants `cInvGramDepth`
   and `cInvGramParam` (and rescaled variants `cInvGramDepthK`, `cInvGramParamK`) depending only on
   $\alpha$ and $\beta$, depth bounds `length_invGramNet_rescaled_le` and `length_invGramNet_le`,
   parameter bounds `nnzCount_invGramNet_rescaled_le` and `nnzCount_invGramNet_prop_le`, and
   existence theorem `exists_reluNet_invGram`.

## Main declarations

* `Papers.arxiv_2404_06834.invLevelConst`
* `Papers.arxiv_2404_06834.invGramEps1`, `Papers.arxiv_2404_06834.invGramEps2`,
  `Papers.arxiv_2404_06834.invGramEps3`, `Papers.arxiv_2404_06834.gramProdNet`,
  `Papers.arxiv_2404_06834.oneSubScaledGramNet`, `Papers.arxiv_2404_06834.invGramNet`,
  `Papers.arxiv_2404_06834.cInvGramDepthK`, `Papers.arxiv_2404_06834.cInvGramParamK`,
  `Papers.arxiv_2404_06834.cInvGramDepth`, `Papers.arxiv_2404_06834.cInvGramParam`,
  `Papers.arxiv_2404_06834.opNorm_inv_gram_sub_invGramNet_le`,
  `Papers.arxiv_2404_06834.length_invGramNet_rescaled_le`,
  `Papers.arxiv_2404_06834.length_invGramNet_le`,
  `Papers.arxiv_2404_06834.nnzCount_invGramNet_rescaled_le`,
  `Papers.arxiv_2404_06834.nnzCount_invGramNet_prop_le`,
  `Papers.arxiv_2404_06834.exists_reluNet_invGram`

## Source correspondence

* Section 4.2, Proposition 3 (`prop: inv BTB`): `invGramEps1`, `invGramEps2`, `invGramEps3`,
  `gramProdNet`, `oneSubScaledGramNet`, `invGramNet`, `opNorm_inv_gram_sub_invGramNet_le`,
  `length_invGramNet_le`, `nnzCount_invGramNet_prop_le`, `exists_reluNet_invGram`.

## Formalization Notes

None.
-/

public section

open scoped Matrix Matrix.Norms.L2Operator

namespace Papers.arxiv_2404_06834

/-! ### 1. Logarithmic Complexity Bounds and Column-Matrix Helpers -/

lemma two_lt_logb_one_div {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε < 1 / 4) :
    2 < Real.logb 2 (1 / ε) := by
  have hb : (1 : ℝ) < 2 := by norm_num
  have h4 : (4 : ℝ) < 1 / ε := by rw [lt_div_iff₀ hε₀]; linarith
  have hlog4 : Real.logb 2 4 = 2 := by
    rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, Real.logb_pow, Real.logb_self_eq_one hb]
    norm_num
  have hlt := Real.logb_lt_logb hb (by norm_num : (0 : ℝ) < 4) h4
  rwa [hlog4] at hlt

lemma one_lt_logb_logb_one_div {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε < 1 / 4) :
    1 < Real.logb 2 (Real.logb 2 (1 / ε)) := by
  have hb : (1 : ℝ) < 2 := by norm_num
  have h2 := two_lt_logb_one_div hε₀ hε₁
  have hlog2 : Real.logb 2 2 = 1 := Real.logb_self_eq_one hb
  have hlt := Real.logb_lt_logb hb (by norm_num : (0 : ℝ) < 2) h2
  rwa [hlog2] at hlt

lemma logb_two_le_self {x : ℝ} (hx : 0 < x) : Real.logb 2 x ≤ x := by
  have hlog2_gt_half : 1 / 2 < Real.log 2 := by
    have h4exp : Real.exp 1 < 4 := by
      have hbd := Real.exp_bound (x := 1) (by norm_num) (n := 4) (by norm_num)
      norm_num [Finset.sum_range_succ, Nat.factorial] at hbd
      linarith [(abs_le.mp hbd).2]
    have h4 : (1 : ℝ) < Real.log 4 := (Real.lt_log_iff_exp_lt (by norm_num)).mpr h4exp
    rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, Real.log_pow, Nat.cast_ofNat] at h4
    linarith
  have hlog_x2 := Real.log_le_sub_one_of_pos (mul_pos hx (by linarith : 0 < Real.log 2))
  rw [Real.log_mul (ne_of_gt hx) (by linarith)] at hlog_x2
  have hlog_log2 : -1 < Real.log (Real.log 2) := by
    have hlog2_lt1 : Real.log 2 < 1 := by
      have h2exp : (2 : ℝ) < Real.exp 1 := by
        linarith [Real.add_one_lt_exp (by norm_num : (1 : ℝ) ≠ 0)]
      exact (Real.log_lt_iff_lt_exp (by norm_num)).mpr h2exp
    calc (-1 : ℝ) < -Real.log 2 := by linarith
      _ = Real.log (1 / 2) := by rw [one_div, Real.log_inv]
      _ < Real.log (Real.log 2) := Real.log_lt_log (by norm_num) hlog2_gt_half
  have hmul : Real.log x ≤ x * Real.log 2 := by linarith
  rw [Real.logb, div_le_iff₀ (by linarith : 0 < Real.log 2)]
  exact hmul

lemma logb_one_div_le_mul_of_le {ε η K : ℝ}
    (hε₀ : 0 < ε) (hε₁ : ε < 1 / 4) (hη₀ : 0 < η) (hK : 1 ≤ K) (hinv : 1 / η ≤ K * (1 / ε)) :
    Real.logb 2 (1 / η) ≤ (Real.logb 2 K / 2 + 1) * Real.logb 2 (1 / ε) := by
  have hb : (1 : ℝ) < 2 := by norm_num
  have h2 := two_lt_logb_one_div hε₀ hε₁
  have hKpos : 0 < K := lt_of_lt_of_le zero_lt_one hK
  have hlogK_nn : 0 ≤ Real.logb 2 K := Real.logb_nonneg hb hK
  have h1 : Real.logb 2 (1 / η) ≤ Real.logb 2 (K * (1 / ε)) :=
    Real.logb_le_logb_of_le hb (div_pos zero_lt_one hη₀) hinv
  have h2mul : Real.logb 2 (K * (1 / ε)) = Real.logb 2 K + Real.logb 2 (1 / ε) :=
    Real.logb_mul (ne_of_gt hKpos) (ne_of_gt (div_pos zero_lt_one hε₀))
  have h3 : Real.logb 2 K ≤ (Real.logb 2 K / 2) * Real.logb 2 (1 / ε) := by nlinarith
  linarith

/-- Constant governing the Neumann-series iteration level `invIterLevel η δ` when `1 / η ≤
K * (1 / ε)`. -/
noncomputable def invLevelConst (K δ : ℝ) : ℝ :=
  max 2 ((Real.log (2 * K / δ) / 2 + Real.log 2) / (-Real.log (1 - δ)) + 1 / 2)

private lemma two_le_invLevelConst (K δ : ℝ) : 2 ≤ invLevelConst K δ :=
  le_max_left _ _

private lemma invIterLevel_and_pow_le {ε η K δ : ℝ}
    (hε₀ : 0 < ε) (hε₁ : ε < 1 / 4) (hη₀ : 0 < η) (hη₁ : η < 1)
    (hδ₀ : 0 < δ) (hδ₁ : δ < 1) (hK : 1 ≤ K) (hinv : 1 / η ≤ K * (1 / ε)) :
    (invIterLevel η δ : ℝ) ≤
        (Real.logb 2 (invLevelConst K δ) + 2) * Real.logb 2 (Real.logb 2 (1 / ε)) ∧
      (2 : ℝ) ^ invIterLevel η δ ≤ 2 * invLevelConst K δ * Real.logb 2 (1 / ε) := by
  let M := invLevelConst K δ
  let x := Real.logb 2 (1 / ε)
  have hx2 : 2 < x := two_lt_logb_one_div hε₀ hε₁
  have hll1 : 1 < Real.logb 2 x := one_lt_logb_logb_one_div hε₀ hε₁
  have hM2 : 2 ≤ M := two_le_invLevelConst K δ
  have h1d_pos : 0 < 1 - δ := sub_pos.mpr hδ₁
  have h1d_lt1 : 1 - δ < 1 := sub_lt_self 1 hδ₀
  have hden_pos : 0 < -Real.log (1 - δ) := neg_pos.mpr (Real.log_neg h1d_pos h1d_lt1)
  have hb : (1 : ℝ) < 2 := by norm_num
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hprod_lt1 : δ * η / 2 < 1 := by nlinarith
  let u := Real.logb (1 - δ) (δ * η / 2) + 1
  have hu_gt1 : 1 < u := by
    have hlogb_pos := Real.logb_pos_of_base_lt_one h1d_pos h1d_lt1 (by positivity) hprod_lt1
    linarith
  have hu_pos : 0 < u := lt_trans zero_lt_one hu_gt1
  have hu_eq : u = Real.log (2 / (δ * η)) / (-Real.log (1 - δ)) + 1 := by
    dsimp [u]
    rw [Real.logb, show Real.log (δ * η / 2) = -Real.log (2 / (δ * η)) by
      rw [← Real.log_inv, inv_div]]
    ring
  have h2_le : 2 / (δ * η) ≤ (2 * K / δ) * (1 / ε) := by
    calc 2 / (δ * η) = (2 / δ) * (1 / η) := by ring
      _ ≤ (2 / δ) * (K * (1 / ε)) := mul_le_mul_of_nonneg_left hinv (by positivity)
      _ = (2 * K / δ) * (1 / ε) := by ring
  have hlog_bound : Real.log (2 / (δ * η)) ≤ Real.log (2 * K / δ) + Real.log 2 * x := by
    have h1 := Real.log_le_log (by positivity) h2_le
    rw [Real.log_mul (by positivity) (by positivity)] at h1
    have hlog_eps : Real.log (1 / ε) = Real.log 2 * x := by
      dsimp [x]; rw [Real.logb, mul_div_cancel₀ _ (ne_of_gt hlog2_pos)]
    linarith
  have h2Kd_ge2 : 2 ≤ 2 * K / δ := by rw [le_div_iff₀ hδ₀]; linarith
  have hlogK_nn : 0 ≤ Real.log (2 * K / δ) := Real.log_nonneg (by linarith)
  have hu_le_Mx : u ≤ M * x := by
    have hnum_le : Real.log (2 / (δ * η)) ≤ (Real.log (2 * K / δ) / 2 + Real.log 2) * x := by
      nlinarith
    have hfrac : Real.log (2 / (δ * η)) / (-Real.log (1 - δ)) ≤
        ((Real.log (2 * K / δ) / 2 + Real.log 2) / (-Real.log (1 - δ))) * x := by
      rw [div_mul_eq_mul_div]
      exact div_le_div_of_nonneg_right hnum_le hden_pos.le
    have h1x : 1 ≤ (1 / 2) * x := by linarith
    have hM_ge : (Real.log (2 * K / δ) / 2 + Real.log 2) / (-Real.log (1 - δ)) + 1 / 2 ≤ M :=
      le_max_right _ _
    have hx_nn : 0 ≤ x := by linarith
    calc u = Real.log (2 / (δ * η)) / (-Real.log (1 - δ)) + 1 := hu_eq
      _ ≤ ((Real.log (2 * K / δ) / 2 + Real.log 2) / (-Real.log (1 - δ))) * x +
          (1 / 2) * x := add_le_add hfrac h1x
      _ = ((Real.log (2 * K / δ) / 2 + Real.log 2) / (-Real.log (1 - δ)) + 1 / 2) * x := by ring
      _ ≤ M * x := mul_le_mul_of_nonneg_right hM_ge hx_nn
  have hl_lt : (invIterLevel η δ : ℝ) < Real.logb 2 u + 1 := by
    have hlog2u_pos : 0 ≤ Real.logb 2 u := Real.logb_nonneg hb hu_gt1.le
    exact Nat.ceil_lt_add_one hlog2u_pos
  have hl_bound : (invIterLevel η δ : ℝ) ≤ (Real.logb 2 M + 2) * Real.logb 2 x := by
    have hlu_le : Real.logb 2 u ≤ Real.logb 2 (M * x) :=
      Real.logb_le_logb_of_le hb hu_pos hu_le_Mx
    rw [Real.logb_mul (by linarith) (by linarith)] at hlu_le
    have hlogM_ge1 : 1 ≤ Real.logb 2 M := by
      rw [← Real.logb_self_eq_one hb]
      exact Real.logb_le_logb_of_le hb (by norm_num) hM2
    nlinarith
  have hpow_bound : (2 : ℝ) ^ invIterLevel η δ ≤ 2 * M * x := by
    have hrpow : (2 : ℝ) ^ (invIterLevel η δ : ℝ) ≤ (2 : ℝ) ^ (Real.logb 2 u + 1) :=
      Real.rpow_le_rpow_of_exponent_le hb.le hl_lt.le
    rw [Real.rpow_natCast] at hrpow
    rw [Real.rpow_add (by norm_num), Real.rpow_logb (by norm_num) (by norm_num) hu_pos,
      Real.rpow_one] at hrpow
    linarith
  exact ⟨hl_bound, hpow_bound⟩

lemma real_logb_max_le_mul_logb_one_div {ε A : ℝ}
    (hε₀ : 0 < ε) (hε₁ : ε < 1 / 4) (hA : 1 ≤ A) :
    Real.logb 2 A ≤ (Real.logb 2 A / 2) * Real.logb 2 (1 / ε) := by
  have h2 := two_lt_logb_one_div hε₀ hε₁
  have hnn : 0 ≤ Real.logb 2 A := Real.logb_nonneg (by norm_num) hA
  nlinarith

/-! ### 2. Reduced Gram Inversion Network (Proposition 3) -/

/-- Tolerance $\varepsilon_1(\varepsilon, \alpha, \beta) :=
\min\left\{\frac{\varepsilon \beta^4}{24 \alpha}, \frac{\beta^2 \sqrt{\varepsilon}}{4},
\frac{\beta^2}{12 \alpha}, \frac{\beta}{3}\right\}$ for $B_\mu$ approximation in
Proposition 3. -/
noncomputable def invGramEps1 (ε α β : ℝ) : ℝ :=
  min (ε * β ^ 4 / (24 * α))
    (min (β ^ 2 * Real.sqrt ε / 4) (min (β ^ 2 / (12 * α)) (β / 3)))

lemma invGramEps1_def (ε α β : ℝ) :
    invGramEps1 ε α β =
      min (ε * β ^ 4 / (24 * α))
        (min (β ^ 2 * Real.sqrt ε / 4) (min (β ^ 2 / (12 * α)) (β / 3))) := by
  rfl

lemma invGramEps1_pos {ε α β : ℝ} (hε : 0 < ε) (hα : 0 < α) (hβ : 0 < β) :
    0 < invGramEps1 ε α β := by
  rw [invGramEps1_def]
  exact lt_min (by positivity) (lt_min (by positivity) (lt_min (by positivity) (by positivity)))

/-- Internal matrix-multiplication tolerance $\varepsilon_2$ for `gramProdNet`, clamped at $1/2$
so `matMulNet` complexity bounds apply unconditionally. -/
noncomputable def invGramEps2 (ε β : ℝ) : ℝ :=
  min (β ^ 4 * ε / 12) (min (β ^ 2 / 6) (1 / 2))

lemma invGramEps2_def (ε β : ℝ) :
    invGramEps2 ε β = min (β ^ 4 * ε / 12) (min (β ^ 2 / 6) (1 / 2)) := by
  rfl

lemma invGramEps2_pos {ε β : ℝ} (hε : 0 < ε) (hβ : 0 < β) :
    0 < invGramEps2 ε β := by
  rw [invGramEps2_def]
  exact lt_min (by positivity) (lt_min (by positivity) (by norm_num))

lemma invGramEps2_le_half (ε β : ℝ) : invGramEps2 ε β ≤ 1 / 2 :=
  (min_le_right _ _).trans (min_le_right _ _)

/-- Internal matrix-inversion tolerance $\varepsilon_3$ for `invGramNet`, clamped at $1/8$ so
`matInvNet` preconditions $\varepsilon_3 \in (0, 1/4)$ hold unconditionally. -/
noncomputable def invGramEps3 (ε α β : ℝ) : ℝ :=
  min (ε / (2 * invGramScale α β)) (1 / 8)

lemma invGramEps3_pos {ε α β : ℝ} (hε : 0 < ε) (hβ : 0 < β) :
    0 < invGramEps3 ε α β := by
  have hlam := invGramScale_pos (α := α) hβ
  rw [invGramEps3]
  exact lt_min (by positivity) (by norm_num)

lemma invGramEps3_lt_quarter (ε α β : ℝ) : invGramEps3 ε α β < 1 / 4 :=
  (min_le_right _ _).trans_lt (by norm_num)

/-- ReLU subnetwork $\Phi_{\varepsilon_1, \varepsilon_2}^{B^T B}$ approximating
$\mu \mapsto \mathrm{vec}(B_\mu^T B_\mu)$ from $\Phi_B \in \mathbb{R}^{p \to N n_{\mathrm{POD}}}$.
-/
noncomputable def gramProdNet {p N nPOD : ℕ} (ΦB : NeuralNetwork.ANN)
    (hinB : ΦB.inDim = p) (houtB : ΦB.outDim = N * nPOD) (α ε₁ ε₂ : ℝ) : NeuralNetwork.ANN :=
  let ΦBT := transposeApproxNet N nPOD ΦB houtB
  let par := parallelNet₂ ΦBT ΦB
  let mul := matMulNet (α + ε₁) ε₂ nPOD N nPOD
  have hmul_in : mul.inDim = par.outDim :=
    (inDim_matMulNet _ _ _ _ _).trans
      ((outDim_parallelNet₂ ΦBT ΦB).trans
        (congrArg₂ (· + ·) (outDim_transposeApproxNet N nPOD ΦB houtB) houtB)).symm
  let cat := sparseConcat mul par hmul_in
  have hcat_in : cat.inDim = (NeuralNetwork.ANN.matrixANN (dup₂Matrix p)).outDim :=
    ((inDim_sparseConcat mul par hmul_in).trans
      ((inDim_parallelNet₂ ΦBT ΦB).trans
        (congrArg₂ (· + ·) ((inDim_transposeApproxNet N nPOD ΦB houtB).trans hinB) hinB))).trans
      (NeuralNetwork.ANN.outDim_matrixANN (dup₂Matrix p)).symm
  cat.comp (NeuralNetwork.ANN.matrixANN (dup₂Matrix p)) hcat_in

@[simp, grind =] lemma inDim_gramProdNet {p N nPOD : ℕ} (ΦB : NeuralNetwork.ANN)
    (hinB : ΦB.inDim = p) (houtB : ΦB.outDim = N * nPOD) (α ε₁ ε₂ : ℝ) :
    (gramProdNet ΦB hinB houtB α ε₁ ε₂).inDim = p :=
  (NeuralNetwork.ANN.inDim_comp _ _ _).trans (NeuralNetwork.ANN.inDim_matrixANN _)

@[simp, grind =] lemma outDim_gramProdNet {p N nPOD : ℕ} (ΦB : NeuralNetwork.ANN)
    (hinB : ΦB.inDim = p) (houtB : ΦB.outDim = N * nPOD) (α ε₁ ε₂ : ℝ) :
    (gramProdNet ΦB hinB houtB α ε₁ ε₂).outDim = nPOD * nPOD :=
  (NeuralNetwork.ANN.outDim_comp _ _ _).trans
    ((outDim_sparseConcat _ _ _).trans (outDim_matMulNet _ _ _ _ _))

private lemma length_gramProdNet {p N nPOD : ℕ} (ΦB : NeuralNetwork.ANN)
    (hinB : ΦB.inDim = p) (houtB : ΦB.outDim = N * nPOD) (α ε₁ ε₂ : ℝ) :
    (gramProdNet ΦB hinB houtB α ε₁ ε₂).length =
      (matMulNet (α + ε₁) ε₂ nPOD N nPOD).length + ΦB.length := by
  dsimp only [gramProdNet]
  rw [NeuralNetwork.ANN.length_comp, NeuralNetwork.ANN.length_matrixANN, length_sparseConcat,
    length_parallelNet₂, length_transposeApproxNet, max_self]
  have h1 : 1 ≤ (matMulNet (α + ε₁) ε₂ nPOD N nPOD).length + ΦB.length := by
    have := ΦB.one_le_length; omega
  omega

private lemma three_le_length_gramProdNet {p N nPOD : ℕ} (ΦB : NeuralNetwork.ANN)
    (hinB : ΦB.inDim = p) (houtB : ΦB.outDim = N * nPOD)
    (hnPOD : 1 ≤ nPOD) (hN : 1 ≤ N) (α ε₁ ε₂ : ℝ) :
    3 ≤ (gramProdNet ΦB hinB houtB α ε₁ ε₂).length := by
  rw [length_gramProdNet]
  have hm := two_le_length_matMulNet (α + ε₁) ε₂ hnPOD hN hnPOD
  have hB := ΦB.one_le_length
  omega

private lemma nnzCount_gramProdNet_le {p N nPOD : ℕ} (ΦB : NeuralNetwork.ANN)
    (hinB : ΦB.inDim = p) (houtB : ΦB.outDim = N * nPOD) (α ε₁ ε₂ : ℝ) :
    nnzCount (gramProdNet ΦB hinB houtB α ε₁ ε₂) ≤
      2 * nnzCount (matMulNet (α + ε₁) ε₂ nPOD N nPOD) + 4 * nnzCount ΦB := by
  dsimp only [gramProdNet]
  let ΦBT := transposeApproxNet N nPOD ΦB houtB
  let par := parallelNet₂ ΦBT ΦB
  let mul := matMulNet (α + ε₁) ε₂ nPOD N nPOD
  have hmul_in : mul.inDim = par.outDim :=
    (inDim_matMulNet _ _ _ _ _).trans
      ((outDim_parallelNet₂ ΦBT ΦB).trans
        (congrArg₂ (· + ·) (outDim_transposeApproxNet N nPOD ΦB houtB) houtB)).symm
  let cat := sparseConcat mul par hmul_in
  have hcat_in : cat.inDim = (NeuralNetwork.ANN.matrixANN (dup₂Matrix p)).outDim :=
    ((inDim_sparseConcat mul par hmul_in).trans
      ((inDim_parallelNet₂ ΦBT ΦB).trans
        (congrArg₂ (· + ·) ((inDim_transposeApproxNet N nPOD ΦB houtB).trans hinB) hinB))).trans
      (NeuralNetwork.ANN.outDim_matrixANN (dup₂Matrix p)).symm
  have hdup := nnzCount_comp_rowSparse_le cat (isRowAtMostOneNonzero_dup₂Matrix p) hcat_in
  have hcat := nnzCount_sparseConcat_le mul par hmul_in
  have hpar : nnzCount par = nnzCount ΦBT + nnzCount ΦB :=
    nnzCount_parallelNet₂_of_length_eq (length_transposeApproxNet N nPOD ΦB houtB)
  have hBT : nnzCount ΦBT = nnzCount ΦB := nnzCount_transposeApproxNet N nPOD ΦB houtB
  calc nnzCount (cat.comp (NeuralNetwork.ANN.matrixANN (dup₂Matrix p)) hcat_in)
      ≤ nnzCount cat := hdup
    _ ≤ 2 * nnzCount mul + 2 * nnzCount par := hcat
    _ = 2 * nnzCount mul + 4 * nnzCount ΦB := by rw [hpar, hBT]; ring

private lemma nnzLayer_last_gramProdNet_le {p N nPOD : ℕ} (ΦB : NeuralNetwork.ANN)
    (hinB : ΦB.inDim = p) (houtB : ΦB.outDim = N * nPOD)
    (hnPOD : 1 ≤ nPOD) (hN : 1 ≤ N) (α ε₁ ε₂ : ℝ) :
    nnzLayer (gramProdNet ΦB hinB houtB α ε₁ ε₂)
      ((gramProdNet ΦB hinB houtB α ε₁ ε₂).length - 1) ≤
      nnzCount (matMulNet (α + ε₁) ε₂ nPOD N nPOD) := by
  dsimp only [gramProdNet]
  let ΦBT := transposeApproxNet N nPOD ΦB houtB
  let par := parallelNet₂ ΦBT ΦB
  let mul := matMulNet (α + ε₁) ε₂ nPOD N nPOD
  have hmul_in : mul.inDim = par.outDim :=
    (inDim_matMulNet _ _ _ _ _).trans
      ((outDim_parallelNet₂ ΦBT ΦB).trans
        (congrArg₂ (· + ·) (outDim_transposeApproxNet N nPOD ΦB houtB) houtB)).symm
  let cat := sparseConcat mul par hmul_in
  have hcat_in : cat.inDim = (NeuralNetwork.ANN.matrixANN (dup₂Matrix p)).outDim :=
    ((inDim_sparseConcat mul par hmul_in).trans
      ((inDim_parallelNet₂ ΦBT ΦB).trans
        (congrArg₂ (· + ·) ((inDim_transposeApproxNet N nPOD ΦB houtB).trans hinB) hinB))).trans
      (NeuralNetwork.ANN.outDim_matrixANN (dup₂Matrix p)).symm
  have hmul2 : 2 ≤ mul.length := two_le_length_matMulNet (α + ε₁) ε₂ hnPOD hN hnPOD
  have hcat_len : 3 ≤ cat.length := by
    rw [length_sparseConcat, length_parallelNet₂]
    have := ΦB.one_le_length; omega
  have hcomp_len : (cat.comp (NeuralNetwork.ANN.matrixANN (dup₂Matrix p)) hcat_in).length =
      cat.length := by
    rw [NeuralNetwork.ANN.length_comp, NeuralNetwork.ANN.length_matrixANN]; omega
  rw [hcomp_len]
  have hlast_idx : cat.length - 1 = (cat.length - 2) + 1 := by omega
  change nnzLayer (cat.comp (NeuralNetwork.ANN.matrixANN (dup₂Matrix p)) hcat_in)
    (cat.length - 1) ≤ nnzCount mul
  rw [hlast_idx, nnzLayer_comp_matrixANN_succ cat (dup₂Matrix p) hcat_in, ← hlast_idx,
    nnzLayer_sparseConcat_last_of_two_le mul par hmul_in hmul2]
  exact Finset.single_le_sum (f := nnzLayer mul) (fun _ _ ↦ Nat.zero_le _)
    (Finset.mem_range.mpr (Nat.sub_lt mul.one_le_length Nat.zero_lt_one))

/-- Affine-shifted ReLU network $\Phi_{\varepsilon_1, \varepsilon_2}^{I - \lambda B^T B}$
approximating $\mu \mapsto \mathrm{vec}(I_{n_{\mathrm{POD}}} - \lambda B_\mu^T B_\mu)$. -/
noncomputable def oneSubScaledGramNet {p N nPOD : ℕ} (ΦB : NeuralNetwork.ANN)
    (hinB : ΦB.inDim = p) (houtB : ΦB.outDim = N * nPOD) (α β ε₁ ε₂ : ℝ) : NeuralNetwork.ANN :=
  let prod := gramProdNet ΦB hinB houtB α ε₁ ε₂
  scaleShiftLastLayer prod (-invGramScale α β)
    (NeuralNetwork.castVec (outDim_gramProdNet ΦB hinB houtB α ε₁ ε₂).symm
      (vecMat (1 : Matrix (Fin nPOD) (Fin nPOD) ℝ)).ofLp)

@[simp, grind =] lemma inDim_oneSubScaledGramNet {p N nPOD : ℕ} (ΦB : NeuralNetwork.ANN)
    (hinB : ΦB.inDim = p) (houtB : ΦB.outDim = N * nPOD) (α β ε₁ ε₂ : ℝ) :
    (oneSubScaledGramNet ΦB hinB houtB α β ε₁ ε₂).inDim = p :=
  inDim_gramProdNet ΦB hinB houtB α ε₁ ε₂

@[simp, grind =] lemma outDim_oneSubScaledGramNet {p N nPOD : ℕ} (ΦB : NeuralNetwork.ANN)
    (hinB : ΦB.inDim = p) (houtB : ΦB.outDim = N * nPOD) (α β ε₁ ε₂ : ℝ) :
    (oneSubScaledGramNet ΦB hinB houtB α β ε₁ ε₂).outDim = nPOD * nPOD :=
  outDim_gramProdNet ΦB hinB houtB α ε₁ ε₂

private lemma length_oneSubScaledGramNet {p N nPOD : ℕ} (ΦB : NeuralNetwork.ANN)
    (hinB : ΦB.inDim = p) (houtB : ΦB.outDim = N * nPOD) (α β ε₁ ε₂ : ℝ) :
    (oneSubScaledGramNet ΦB hinB houtB α β ε₁ ε₂).length =
      (matMulNet (α + ε₁) ε₂ nPOD N nPOD).length + ΦB.length :=
  (length_scaleShiftLastLayer _ _ _).trans (length_gramProdNet ΦB hinB houtB α ε₁ ε₂)

private lemma nnzVec_castVec {m n : ℕ} (h : m = n) (v : Fin n → ℝ) :
    nnzVec (NeuralNetwork.castVec h v) = nnzVec v := by
  subst h; rfl

private lemma nat_le_add_of_le_trans {a b c d e : ℕ}
    (h1 : a ≤ b + c) (h2 : c = d) (h3 : b ≤ e) : a ≤ e + d :=
  h2 ▸ h1.trans (Nat.add_le_add_right h3 c)

private lemma nnzCount_oneSubScaledGramNet_le {p N nPOD : ℕ} (ΦB : NeuralNetwork.ANN)
    (hinB : ΦB.inDim = p) (houtB : ΦB.outDim = N * nPOD) (α β ε₁ ε₂ : ℝ) :
    nnzCount (oneSubScaledGramNet ΦB hinB houtB α β ε₁ ε₂) ≤
      2 * nnzCount (matMulNet (α + ε₁) ε₂ nPOD N nPOD) + 4 * nnzCount ΦB + nPOD :=
  nat_le_add_of_le_trans
    (nnzCount_scaleShiftLastLayer_le (gramProdNet ΦB hinB houtB α ε₁ ε₂)
      (-invGramScale α β)
      (NeuralNetwork.castVec (outDim_gramProdNet ΦB hinB houtB α ε₁ ε₂).symm
        (vecMat (1 : Matrix (Fin nPOD) (Fin nPOD) ℝ)).ofLp))
    ((nnzVec_castVec (outDim_gramProdNet ΦB hinB houtB α ε₁ ε₂).symm _).trans
      (nnzVec_vecMat_one nPOD))
    (nnzCount_gramProdNet_le ΦB hinB houtB α ε₁ ε₂)

private lemma nnzLayer_scaleShiftChain_last_le {m : ℕ} (lam : ℝ) :
    ∀ {n : ℕ} (ch : NeuralNetwork.ANNChain m n) (c : Fin n → ℝ),
      nnzLayer (NeuralNetwork.ANN.mk m n (scaleShiftChain lam c ch)) (ch.length - 1) ≤
        nnzLayer (NeuralNetwork.ANN.mk m n ch) (ch.length - 1) + nnzVec c
  | _, NeuralNetwork.ANNChain.single L, c => by
    change nnzLayer (NeuralNetwork.ANN.mk _ _
        (NeuralNetwork.ANNChain.single ⟨lam • L.weight, lam • L.bias + c⟩)) 0 ≤
      nnzLayer (NeuralNetwork.ANN.mk _ _ (NeuralNetwork.ANNChain.single L)) 0 + nnzVec c
    rw [nnzLayer_mk_single, ite_eq_left rfl, nnzLayer_mk_single, ite_eq_left rfl,
      layerNnz_mk, layerNnz_mk]
    have hW := nnzMatrix_smul_le lam L.weight
    have hb := (nnzVec_add_le (lam • L.bias) c).trans
      (Nat.add_le_add_right (nnzVec_smul_le lam L.bias) _)
    omega
  | _, NeuralNetwork.ANNChain.cons head tail, c => by
    have ht := tail.one_le_length
    have hidx : (NeuralNetwork.ANNChain.cons head tail).length - 1 = (tail.length - 1) + 1 := by
      rw [NeuralNetwork.ANNChain.length_cons]; omega
    rw [hidx]
    change nnzLayer (NeuralNetwork.ANN.mk _ _
        (NeuralNetwork.ANNChain.cons head (scaleShiftChain lam c tail)))
        ((tail.length - 1) + 1) ≤
      nnzLayer (NeuralNetwork.ANN.mk _ _ (NeuralNetwork.ANNChain.cons head tail))
        ((tail.length - 1) + 1) + nnzVec c
    rw [nnzLayer_mk_cons_succ, nnzLayer_mk_cons_succ]
    exact nnzLayer_scaleShiftChain_last_le lam tail c

private lemma nnzLayer_scaleShiftLastLayer_last_le (Φ : NeuralNetwork.ANN) (lam : ℝ)
    (c : Fin Φ.outDim → ℝ) :
    nnzLayer (scaleShiftLastLayer Φ lam c) (Φ.length - 1) ≤
      nnzLayer Φ (Φ.length - 1) + nnzVec c := by
  rcases Φ with ⟨m, n, ch⟩
  exact nnzLayer_scaleShiftChain_last_le lam ch c

private lemma nnzLayer_last_oneSubScaledGramNet_le {p N nPOD : ℕ} (ΦB : NeuralNetwork.ANN)
    (hinB : ΦB.inDim = p) (houtB : ΦB.outDim = N * nPOD)
    (hnPOD : 1 ≤ nPOD) (hN : 1 ≤ N) (α β ε₁ ε₂ : ℝ) :
    nnzLayer (oneSubScaledGramNet ΦB hinB houtB α β ε₁ ε₂)
      ((oneSubScaledGramNet ΦB hinB houtB α β ε₁ ε₂).length - 1) ≤
      nnzCount (matMulNet (α + ε₁) ε₂ nPOD N nPOD) + nPOD := by
  have hlen : (oneSubScaledGramNet ΦB hinB houtB α β ε₁ ε₂).length =
      (gramProdNet ΦB hinB houtB α ε₁ ε₂).length :=
    length_scaleShiftLastLayer _ _ _
  rw [hlen]
  exact nat_le_add_of_le_trans
    (nnzLayer_scaleShiftLastLayer_last_le (gramProdNet ΦB hinB houtB α ε₁ ε₂)
      (-invGramScale α β)
      (NeuralNetwork.castVec (outDim_gramProdNet ΦB hinB houtB α ε₁ ε₂).symm
        (vecMat (1 : Matrix (Fin nPOD) (Fin nPOD) ℝ)).ofLp))
    ((nnzVec_castVec (outDim_gramProdNet ΦB hinB houtB α ε₁ ε₂).symm _).trans
      (nnzVec_vecMat_one nPOD))
    (nnzLayer_last_gramProdNet_le ΦB hinB houtB hnPOD hN α ε₁ ε₂)

lemma invGramCatDim {p N nPOD : ℕ} (ΦB : NeuralNetwork.ANN)
    (hinB : ΦB.inDim = p) (houtB : ΦB.outDim = N * nPOD) (α β ε : ℝ) :
    (matInvNet (invGramEps3 ε α β) (invGramDelta α β / 2) nPOD).inDim =
      (oneSubScaledGramNet ΦB hinB houtB α β
        (invGramEps1 ε α β) (invGramEps2 ε β)).outDim :=
  (inDim_matInvNet _ _ _).trans (outDim_oneSubScaledGramNet ΦB hinB houtB _ _ _ _).symm

/-- Explicit ReLU neural network $\Phi_{\mathrm{inv}; \varepsilon}^{B^T B}$ approximating
$\mu \mapsto \mathrm{vec}((B_\mu^T B_\mu)^{-1})$ on $\mathcal{D}$ using `invGramEps1`,
`invGramEps2`, and `invGramEps3`. -/
noncomputable def invGramNet {p N nPOD : ℕ} (ΦB : NeuralNetwork.ANN)
    (hinB : ΦB.inDim = p) (houtB : ΦB.outDim = N * nPOD) (α β ε : ℝ) : NeuralNetwork.ANN :=
  NeuralNetwork.ANN.scalarMul (invGramScale α β)
    (sparseConcat (matInvNet (invGramEps3 ε α β) (invGramDelta α β / 2) nPOD)
      (oneSubScaledGramNet ΦB hinB houtB α β (invGramEps1 ε α β) (invGramEps2 ε β))
      (invGramCatDim ΦB hinB houtB α β ε))

@[simp, grind =] lemma inDim_invGramNet {p N nPOD : ℕ} (ΦB : NeuralNetwork.ANN)
    (hinB : ΦB.inDim = p) (houtB : ΦB.outDim = N * nPOD) (α β ε : ℝ) :
    (invGramNet ΦB hinB houtB α β ε).inDim = p := by
  dsimp only [invGramNet]
  rw [NeuralNetwork.ANN.inDim_scalarMul, inDim_sparseConcat, inDim_oneSubScaledGramNet]

@[simp, grind =] lemma outDim_invGramNet {p N nPOD : ℕ} (ΦB : NeuralNetwork.ANN)
    (hinB : ΦB.inDim = p) (houtB : ΦB.outDim = N * nPOD) (α β ε : ℝ) :
    (invGramNet ΦB hinB houtB α β ε).outDim = nPOD * nPOD := by
  dsimp only [invGramNet]
  rw [NeuralNetwork.ANN.outDim_scalarMul, outDim_sparseConcat, outDim_matInvNet]

private lemma length_invGramNet {p N nPOD : ℕ} (ΦB : NeuralNetwork.ANN)
    (hinB : ΦB.inDim = p) (houtB : ΦB.outDim = N * nPOD) (α β ε : ℝ) :
    (invGramNet ΦB hinB houtB α β ε).length =
      (matInvNet (invGramEps3 ε α β) (invGramDelta α β / 2) nPOD).length +
        (matMulNet (α + invGramEps1 ε α β) (invGramEps2 ε β) nPOD N nPOD).length + ΦB.length := by
  dsimp only [invGramNet]
  rw [NeuralNetwork.ANN.length_scalarMul, length_sparseConcat, length_oneSubScaledGramNet]
  ring

private lemma nnzCount_invGramNet_le {p N nPOD : ℕ} (ΦB : NeuralNetwork.ANN)
    (hinB : ΦB.inDim = p) (houtB : ΦB.outDim = N * nPOD)
    (hnPOD : 1 ≤ nPOD) (hN : 1 ≤ N) (α β ε : ℝ) :
    nnzCount (invGramNet ΦB hinB houtB α β ε) ≤
      2 * nnzCount (matInvNet (invGramEps3 ε α β) (invGramDelta α β / 2) nPOD) +
        3 * nnzCount (matMulNet (α + invGramEps1 ε α β) (invGramEps2 ε β) nPOD N nPOD) +
        2 * nPOD + 4 * nnzCount ΦB := by
  let subNet := oneSubScaledGramNet ΦB hinB houtB α β (invGramEps1 ε α β) (invGramEps2 ε β)
  let invNet := matInvNet (invGramEps3 ε α β) (invGramDelta α β / 2) nPOD
  have hsc_mul := nnzCount_scalarMul_le (invGramScale α β)
    (sparseConcat invNet subNet (invGramCatDim ΦB hinB houtB α β ε))
  have hsc := nnzCount_sparseConcat_le_add_two_mul invNet subNet
    (invGramCatDim ΦB hinB houtB α β ε)
  have hsub := nnzCount_oneSubScaledGramNet_le ΦB hinB houtB α β
    (invGramEps1 ε α β) (invGramEps2 ε β)
  have hlast := nnzLayer_last_oneSubScaledGramNet_le ΦB hinB houtB hnPOD hN α β
    (invGramEps1 ε α β) (invGramEps2 ε β)
  calc nnzCount (invGramNet ΦB hinB houtB α β ε)
      ≤ nnzCount (sparseConcat invNet subNet (invGramCatDim ΦB hinB houtB α β ε)) := hsc_mul
    _ ≤ nnzCount subNet + nnzLayer subNet (subNet.length - 1) + 2 * nnzCount invNet := hsc
    _ ≤ (2 * nnzCount (matMulNet (α + invGramEps1 ε α β) (invGramEps2 ε β) nPOD N nPOD) +
          4 * nnzCount ΦB + nPOD) +
          (nnzCount (matMulNet (α + invGramEps1 ε α β) (invGramEps2 ε β) nPOD N nPOD) + nPOD) +
          2 * nnzCount invNet :=
        Nat.add_le_add (Nat.add_le_add hsub hlast) le_rfl
    _ = 2 * nnzCount invNet +
          3 * nnzCount (matMulNet (α + invGramEps1 ε α β) (invGramEps2 ε β) nPOD N nPOD) +
          2 * nPOD + 4 * nnzCount ΦB := by ring

private lemma matrVec_realizeReluAt_gramProdNet {p N nPOD : ℕ} (ΦB : NeuralNetwork.ANN)
    (hinB : ΦB.inDim = p) (houtB : ΦB.outDim = N * nPOD) (α ε₁ ε₂ : ℝ)
    (μ : EuclideanSpace ℝ (Fin p)) :
    let ΦBT := transposeApproxNet N nPOD ΦB houtB
    let R_B := matrVec (realizeReluAt ΦB hinB houtB μ)
    let R_BT := matrVec (realizeReluAt ΦBT
      ((inDim_transposeApproxNet N nPOD ΦB houtB).trans hinB)
      (outDim_transposeApproxNet N nPOD ΦB houtB) μ)
    matrVec (realizeReluAt (gramProdNet ΦB hinB houtB α ε₁ ε₂)
      (inDim_gramProdNet ΦB hinB houtB α ε₁ ε₂)
      (outDim_gramProdNet ΦB hinB houtB α ε₁ ε₂) μ) =
      matrVec (realizeReluAt (matMulNet (α + ε₁) ε₂ nPOD N nPOD)
        (inDim_matMulNet _ _ _ _ _) (outDim_matMulNet _ _ _ _ _)
        (WithLp.toLp 2 (Fin.append (vecMat R_BT).ofLp (vecMat R_B).ofLp))) := by
  dsimp only [gramProdNet]
  let ΦBT := transposeApproxNet N nPOD ΦB houtB
  let par := parallelNet₂ ΦBT ΦB
  let mul := matMulNet (α + ε₁) ε₂ nPOD N nPOD
  have hBT_in : ΦBT.inDim = p := (inDim_transposeApproxNet N nPOD ΦB houtB).trans hinB
  have hBT_out : ΦBT.outDim = nPOD * N := outDim_transposeApproxNet N nPOD ΦB houtB
  have hpar_in : par.inDim = p + p :=
    (inDim_parallelNet₂ ΦBT ΦB).trans (congrArg₂ (· + ·) hBT_in hinB)
  have hpar_out : par.outDim = nPOD * N + N * nPOD :=
    (outDim_parallelNet₂ ΦBT ΦB).trans (congrArg₂ (· + ·) hBT_out houtB)
  have hmul_in : mul.inDim = par.outDim := (inDim_matMulNet _ _ _ _ _).trans hpar_out.symm
  let cat := sparseConcat mul par hmul_in
  have hcat_in : cat.inDim = p + p := (inDim_sparseConcat mul par hmul_in).trans hpar_in
  have hcat_out : cat.outDim = nPOD * nPOD :=
    (outDim_sparseConcat mul par hmul_in).trans (outDim_matMulNet _ _ _ _ _)
  have hcomp := realizeReluAt_comp cat (NeuralNetwork.ANN.matrixANN (dup₂Matrix p))
    (hcat_in.trans (NeuralNetwork.ANN.outDim_matrixANN (dup₂Matrix p)).symm)
    (NeuralNetwork.ANN.inDim_matrixANN (dup₂Matrix p))
    (NeuralNetwork.ANN.outDim_matrixANN (dup₂Matrix p)) hcat_in hcat_out μ
  have hdup : realizeReluAt (NeuralNetwork.ANN.matrixANN (dup₂Matrix p))
      (NeuralNetwork.ANN.inDim_matrixANN (dup₂Matrix p))
      (NeuralNetwork.ANN.outDim_matrixANN (dup₂Matrix p)) μ =
      WithLp.toLp 2 (Fin.append μ.ofLp μ.ofLp) := PiLp.ext fun i ↦ by
    change ((NeuralNetwork.ANN.matrixANN (dup₂Matrix p)).realize NeuralNetwork.relu μ.ofLp) i =
      Fin.append μ.ofLp μ.ofLp i
    rw [NeuralNetwork.ANN.realize_matrixANN, mulVec_dup₂Matrix]
  have hsc := realizeReluAt_sparseConcat mul par hmul_in hpar_in hpar_out
    (inDim_matMulNet _ _ _ _ _) (outDim_matMulNet _ _ _ _ _)
    (WithLp.toLp 2 (Fin.append μ.ofLp μ.ofLp))
  have hpar_eval : realizeReluAt par hpar_in hpar_out
      (WithLp.toLp 2 (Fin.append μ.ofLp μ.ofLp)) =
      WithLp.toLp 2 (Fin.append
        (vecMat (matrVec (realizeReluAt ΦBT hBT_in hBT_out μ))).ofLp
        (vecMat (matrVec (realizeReluAt ΦB hinB houtB μ))).ofLp) := by
    rw [vecMat_matrVec, vecMat_matrVec]
    dsimp only [par]
    rcases ΦBT with ⟨i₁, o₁, c₁⟩
    rcases ΦB with ⟨i₂, o₂, c₂⟩
    change i₁ = p at hBT_in; change o₁ = nPOD * N at hBT_out
    change i₂ = p at hinB; change o₂ = N * nPOD at houtB
    subst hBT_in; subst hBT_out; subst hinB; subst houtB
    exact realizeReluAt_parallelNet₂ ⟨_, _, c₁⟩ ⟨_, _, c₂⟩ μ μ
  change matrVec (realizeReluAt (cat.comp (NeuralNetwork.ANN.matrixANN (dup₂Matrix p)) _)
    ((NeuralNetwork.ANN.inDim_comp _ _ _).trans (NeuralNetwork.ANN.inDim_matrixANN _))
    hcat_out μ) = _
  rw [hcomp, hdup, hsc, hpar_eval]

private lemma matrVec_realizeReluAt_oneSubScaledGramNet {p N nPOD : ℕ} (ΦB : NeuralNetwork.ANN)
    (hinB : ΦB.inDim = p) (houtB : ΦB.outDim = N * nPOD) (α β ε₁ ε₂ : ℝ)
    (μ : EuclideanSpace ℝ (Fin p)) :
    matrVec (realizeReluAt (oneSubScaledGramNet ΦB hinB houtB α β ε₁ ε₂)
      (inDim_oneSubScaledGramNet ΦB hinB houtB α β ε₁ ε₂)
      (outDim_oneSubScaledGramNet ΦB hinB houtB α β ε₁ ε₂) μ) =
      (1 : Matrix (Fin nPOD) (Fin nPOD) ℝ) -
        invGramScale α β • matrVec (realizeReluAt (gramProdNet ΦB hinB houtB α ε₁ ε₂)
          (inDim_gramProdNet ΦB hinB houtB α ε₁ ε₂)
          (outDim_gramProdNet ΦB hinB houtB α ε₁ ε₂) μ) := by
  let prod := gramProdNet ΦB hinB houtB α ε₁ ε₂
  let lam := invGramScale α β
  let c : Fin prod.outDim → ℝ :=
    NeuralNetwork.castVec (outDim_gramProdNet ΦB hinB houtB α ε₁ ε₂).symm
      (vecMat (1 : Matrix (Fin nPOD) (Fin nPOD) ℝ)).ofLp
  have hreal : realizeReluAt (oneSubScaledGramNet ΦB hinB houtB α β ε₁ ε₂)
      (inDim_oneSubScaledGramNet ΦB hinB houtB α β ε₁ ε₂)
      (outDim_oneSubScaledGramNet ΦB hinB houtB α β ε₁ ε₂) μ =
      (-lam) • realizeReluAt prod (inDim_gramProdNet ΦB hinB houtB α ε₁ ε₂)
        (outDim_gramProdNet ΦB hinB houtB α ε₁ ε₂) μ +
      vecMat (1 : Matrix (Fin nPOD) (Fin nPOD) ℝ) := by
    apply PiLp.ext; intro idx
    have hidx : (idx.cast (outDim_gramProdNet ΦB hinB houtB α ε₁ ε₂).symm).cast
        (outDim_gramProdNet ΦB hinB houtB α ε₁ ε₂) = idx := by ext; rfl
    have hr := congrFun (realize_scaleShiftLastLayer prod (-lam) c NeuralNetwork.relu
      (NeuralNetwork.castVec (inDim_gramProdNet ΦB hinB houtB α ε₁ ε₂) μ.ofLp))
      (idx.cast (outDim_gramProdNet ΦB hinB houtB α ε₁ ε₂).symm)
    have hr' : (scaleShiftLastLayer prod (-lam) c).realize NeuralNetwork.relu
        (NeuralNetwork.castVec (inDim_gramProdNet ΦB hinB houtB α ε₁ ε₂) μ.ofLp)
        (idx.cast (outDim_gramProdNet ΦB hinB houtB α ε₁ ε₂).symm) =
      (-lam) * (prod.realize NeuralNetwork.relu
        (NeuralNetwork.castVec (inDim_gramProdNet ΦB hinB houtB α ε₁ ε₂) μ.ofLp)
        (idx.cast (outDim_gramProdNet ΦB hinB houtB α ε₁ ε₂).symm)) +
        c (idx.cast (outDim_gramProdNet ΦB hinB houtB α ε₁ ε₂).symm) := hr
    have hlhs : (realizeReluAt (oneSubScaledGramNet ΦB hinB houtB α β ε₁ ε₂)
        (inDim_oneSubScaledGramNet ΦB hinB houtB α β ε₁ ε₂)
        (outDim_oneSubScaledGramNet ΦB hinB houtB α β ε₁ ε₂) μ).ofLp idx =
      (scaleShiftLastLayer prod (-lam) c).realize NeuralNetwork.relu
        (NeuralNetwork.castVec (inDim_gramProdNet ΦB hinB houtB α ε₁ ε₂) μ.ofLp)
        (idx.cast (outDim_gramProdNet ΦB hinB houtB α ε₁ ε₂).symm) := rfl
    have hrhs : ((-lam) • realizeReluAt prod (inDim_gramProdNet ΦB hinB houtB α ε₁ ε₂)
        (outDim_gramProdNet ΦB hinB houtB α ε₁ ε₂) μ +
        vecMat (1 : Matrix (Fin nPOD) (Fin nPOD) ℝ)).ofLp idx =
      (-lam) * (prod.realize NeuralNetwork.relu
        (NeuralNetwork.castVec (inDim_gramProdNet ΦB hinB houtB α ε₁ ε₂) μ.ofLp)
        (idx.cast (outDim_gramProdNet ΦB hinB houtB α ε₁ ε₂).symm)) +
        c (idx.cast (outDim_gramProdNet ΦB hinB houtB α ε₁ ε₂).symm) := by
      have hc_eq : c (idx.cast (outDim_gramProdNet ΦB hinB houtB α ε₁ ε₂).symm) =
          (vecMat (1 : Matrix (Fin nPOD) (Fin nPOD) ℝ)).ofLp idx :=
        (NeuralNetwork.castVec_apply (outDim_gramProdNet ΦB hinB houtB α ε₁ ε₂).symm
          ((vecMat (1 : Matrix (Fin nPOD) (Fin nPOD) ℝ)).ofLp : Fin (nPOD * nPOD) → ℝ)
          (idx.cast (outDim_gramProdNet ΦB hinB houtB α ε₁ ε₂).symm)).trans
          (congrArg (vecMat (1 : Matrix (Fin nPOD) (Fin nPOD) ℝ)).ofLp hidx)
      rw [hc_eq]
      rfl
    exact hlhs.trans (hr'.trans hrhs.symm)
  rw [hreal, matrVec_add, matrVec_smul, matrVec_vecMat, neg_smul, sub_eq_add_neg, add_comm]

private lemma matrVec_realizeReluAt_invGramNet {p N nPOD : ℕ} (ΦB : NeuralNetwork.ANN)
    (hinB : ΦB.inDim = p) (houtB : ΦB.outDim = N * nPOD) (α β ε : ℝ)
    (μ : EuclideanSpace ℝ (Fin p)) :
    let ε₁ := invGramEps1 ε α β
    let ε₂ := invGramEps2 ε β
    let ε₃ := invGramEps3 ε α β
    let delta := invGramDelta α β
    let lam := invGramScale α β
    let subNet := oneSubScaledGramNet ΦB hinB houtB α β ε₁ ε₂
    let invNet := matInvNet ε₃ (delta / 2) nPOD
    let R_sub := realizeReluAt subNet (inDim_oneSubScaledGramNet ΦB hinB houtB α β ε₁ ε₂)
      (outDim_oneSubScaledGramNet ΦB hinB houtB α β ε₁ ε₂) μ
    matrVec (realizeReluAt (invGramNet ΦB hinB houtB α β ε)
      (inDim_invGramNet ΦB hinB houtB α β ε)
      (outDim_invGramNet ΦB hinB houtB α β ε) μ) =
      lam • matrVec (realizeReluAt invNet (inDim_matInvNet ε₃ (delta / 2) nPOD)
        (outDim_matInvNet ε₃ (delta / 2) nPOD) R_sub) := by
  let subNet := oneSubScaledGramNet ΦB hinB houtB α β (invGramEps1 ε α β) (invGramEps2 ε β)
  let invNet := matInvNet (invGramEps3 ε α β) (invGramDelta α β / 2) nPOD
  let hcat := invGramCatDim ΦB hinB houtB α β ε
  have hcat_in : (sparseConcat invNet subNet hcat).inDim = p :=
    (inDim_sparseConcat invNet subNet hcat).trans
      (inDim_oneSubScaledGramNet ΦB hinB houtB α β (invGramEps1 ε α β) (invGramEps2 ε β))
  have hcat_out : (sparseConcat invNet subNet hcat).outDim = nPOD * nPOD :=
    (outDim_sparseConcat invNet subNet hcat).trans
      (outDim_matInvNet (invGramEps3 ε α β) (invGramDelta α β / 2) nPOD)
  have hreal_sm : realizeReluAt
      (NeuralNetwork.ANN.scalarMul (invGramScale α β) (sparseConcat invNet subNet hcat))
      ((NeuralNetwork.ANN.inDim_scalarMul (invGramScale α β) _).trans hcat_in)
      ((NeuralNetwork.ANN.outDim_scalarMul (invGramScale α β) _).trans hcat_out) μ =
      invGramScale α β • realizeReluAt (sparseConcat invNet subNet hcat) hcat_in hcat_out μ := by
    apply PiLp.ext; intro idx
    have hr := congrFun (NeuralNetwork.ANN.realize_scalarMul (invGramScale α β)
      (sparseConcat invNet subNet hcat) NeuralNetwork.relu (NeuralNetwork.castVec hcat_in μ.ofLp))
      (idx.cast hcat_out.symm)
    have hr' : (NeuralNetwork.ANN.scalarMul (invGramScale α β)
          (sparseConcat invNet subNet hcat)).realize
        NeuralNetwork.relu (NeuralNetwork.castVec hcat_in μ.ofLp) (idx.cast hcat_out.symm) =
      invGramScale α β * ((sparseConcat invNet subNet hcat).realize NeuralNetwork.relu
        (NeuralNetwork.castVec hcat_in μ.ofLp) (idx.cast hcat_out.symm)) := hr
    have hlhs : (realizeReluAt
        (NeuralNetwork.ANN.scalarMul (invGramScale α β) (sparseConcat invNet subNet hcat))
        ((NeuralNetwork.ANN.inDim_scalarMul (invGramScale α β) _).trans hcat_in)
        ((NeuralNetwork.ANN.outDim_scalarMul (invGramScale α β) _).trans hcat_out) μ).ofLp idx =
      (NeuralNetwork.ANN.scalarMul (invGramScale α β) (sparseConcat invNet subNet hcat)).realize
        NeuralNetwork.relu (NeuralNetwork.castVec hcat_in μ.ofLp) (idx.cast hcat_out.symm) := by
      simp [NeuralNetwork.ANN.realizeAt_apply]
    exact hlhs.trans hr'
  have hsc := realizeReluAt_sparseConcat invNet subNet hcat
    (inDim_oneSubScaledGramNet ΦB hinB houtB α β (invGramEps1 ε α β) (invGramEps2 ε β))
    (outDim_oneSubScaledGramNet ΦB hinB houtB α β (invGramEps1 ε α β) (invGramEps2 ε β))
    (inDim_matInvNet (invGramEps3 ε α β) (invGramDelta α β / 2) nPOD)
    (outDim_matInvNet (invGramEps3 ε α β) (invGramDelta α β / 2) nPOD) μ
  change matrVec (realizeReluAt
      (NeuralNetwork.ANN.scalarMul (invGramScale α β) (sparseConcat invNet subNet hcat))
      ((NeuralNetwork.ANN.inDim_scalarMul (invGramScale α β) _).trans hcat_in)
      ((NeuralNetwork.ANN.outDim_scalarMul (invGramScale α β) _).trans hcat_out) μ) = _
  rw [hreal_sm, matrVec_smul, hsc]

/-- **Spectral-norm approximation error for `invGramNet`** (Proposition 3, error estimate):
for any $\varepsilon > 0$ (even $\varepsilon \ge 1/4$), if $B_\mu$ satisfies the uniform Gram
spectrum containment $\sigma(B_\mu^T B_\mu) \subseteq [\beta^2, \alpha^2]$ ($0 < \beta < \alpha$)
and $\Phi_B$ approximates $B_\mu$ within $\varepsilon_1 = \mathrm{invGramEps1}(\varepsilon, \alpha,
\beta)$ on $\mathcal{D}$, then `invGramNet` approximates $(B_\mu^T B_\mu)^{-1}$ within
$\varepsilon$ uniformly on $\mathcal{D}$. -/
theorem opNorm_inv_gram_sub_invGramNet_le {p N nPOD : ℕ}
    {D : Set (EuclideanSpace ℝ (Fin p))}
    {B : EuclideanSpace ℝ (Fin p) → Matrix (Fin N) (Fin nPOD) ℝ}
    {α β ε : ℝ} (hβ : 0 < β) (hβα : β < α) (hε : 0 < ε) (hnPOD : 1 ≤ nPOD) (hN : 1 ≤ N)
    (hSpec : ∀ μ ∈ D, spectrum ℝ ((B μ)ᵀ * B μ) ⊆ Set.Icc (β ^ 2) (α ^ 2))
    (ΦB : NeuralNetwork.ANN) (hinB : ΦB.inDim = p) (houtB : ΦB.outDim = N * nPOD)
    (herrB : ∀ μ ∈ D, ‖B μ - matrVec (realizeReluAt ΦB hinB houtB μ)‖ ≤ invGramEps1 ε α β) :
    ∀ μ ∈ D,
      ‖((B μ)ᵀ * B μ)⁻¹ -
        matrVec (realizeReluAt (invGramNet ΦB hinB houtB α β ε)
          (inDim_invGramNet ΦB hinB houtB α β ε)
          (outDim_invGramNet ΦB hinB houtB α β ε) μ)‖ ≤ ε := by
  intro μ hμ
  let ε₁ := invGramEps1 ε α β
  let ε₂ := invGramEps2 ε β
  let ε₃ := invGramEps3 ε α β
  let delta := invGramDelta α β
  let lam := invGramScale α β
  have hα : 0 < α := hβ.trans hβα
  have hε₁_pos : 0 < ε₁ := invGramEps1_pos hε hα hβ
  have hε₂_pos : 0 < ε₂ := invGramEps2_pos hε hβ
  have hε₃_pos : 0 < ε₃ := invGramEps3_pos hε hβ
  have hε₃_lt : ε₃ < 1 / 4 := invGramEps3_lt_quarter ε α β
  have hlam_pos : 0 < lam := invGramScale_pos hβ
  have hdel_mem := invGramDelta_mem_Ioo hβ hβα
  have hd2_pos : 0 < delta / 2 := by linarith [hdel_mem.1]
  have hd2_lt1 : delta / 2 < 1 := by linarith [hdel_mem.2]
  have hB_norm : ‖B μ‖ ≤ α := opNorm_le_of_gram_spectrum_subset hα.le (hSpec μ hμ)
  have hBT_norm : ‖(B μ)ᵀ‖ ≤ α := opNorm_transpose_le_of_gram_spectrum_subset hα.le (hSpec μ hμ)
  let R_B := matrVec (realizeReluAt ΦB hinB houtB μ)
  let ΦBT := transposeApproxNet N nPOD ΦB houtB
  let R_BT := matrVec (realizeReluAt ΦBT
    ((inDim_transposeApproxNet N nPOD ΦB houtB).trans hinB)
    (outDim_transposeApproxNet N nPOD ΦB houtB) μ)
  have hRB_err : ‖B μ - R_B‖ ≤ ε₁ := herrB μ hμ
  have hRBT_err : ‖(B μ)ᵀ - R_BT‖ ≤ ε₁ := by
    rw [opNorm_transpose_sub_transposeApproxNet ΦB hinB houtB]
    exact hRB_err
  have hRB_norm : ‖R_B‖ ≤ α + ε₁ := by
    have heq : R_B = B μ - (B μ - R_B) := (sub_sub_cancel (B μ) R_B).symm
    rw [heq]
    exact (norm_sub_le _ _).trans (add_le_add hB_norm hRB_err)
  have hRBT_norm : ‖R_BT‖ ≤ α + ε₁ := by
    have heq : R_BT = (B μ)ᵀ - ((B μ)ᵀ - R_BT) := (sub_sub_cancel (B μ)ᵀ R_BT).symm
    rw [heq]
    exact (norm_sub_le _ _).trans (add_le_add hBT_norm hRBT_err)
  have hZ_pos : 0 < α + ε₁ := add_pos hα hε₁_pos
  let P_hat := matrVec (realizeReluAt (gramProdNet ΦB hinB houtB α ε₁ ε₂)
    (inDim_gramProdNet ΦB hinB houtB α ε₁ ε₂)
    (outDim_gramProdNet ΦB hinB houtB α ε₁ ε₂) μ)
  have hmul_err : ‖R_BT * R_B - P_hat‖ ≤ ε₂ := by
    dsimp only [P_hat]
    rw [matrVec_realizeReluAt_gramProdNet]
    exact norm_matMul_sub_matMulNet_le hnPOD hN hnPOD hZ_pos hε₂_pos R_BT R_B hRBT_norm hRB_norm
  have hterm1 : ‖(B μ)ᵀ * (B μ - R_B)‖ ≤ α * ε₁ :=
    (Matrix.l2_opNorm_mul _ _).trans
      (mul_le_mul hBT_norm hRB_err (norm_nonneg _) hα.le)
  have hterm2 : ‖((B μ)ᵀ - R_BT) * R_B‖ ≤ (α + ε₁) * ε₁ := by
    calc ‖((B μ)ᵀ - R_BT) * R_B‖
        ≤ ‖(B μ)ᵀ - R_BT‖ * ‖R_B‖ := Matrix.l2_opNorm_mul _ _
      _ ≤ ε₁ * (α + ε₁) := mul_le_mul hRBT_err hRB_norm (norm_nonneg _) hε₁_pos.le
      _ = (α + ε₁) * ε₁ := mul_comm _ _
  have hP_err : ‖(B μ)ᵀ * B μ - P_hat‖ ≤ 2 * α * ε₁ + ε₁ ^ 2 + ε₂ := by
    have hdec : (B μ)ᵀ * B μ - P_hat =
        ((B μ)ᵀ * (B μ - R_B) + ((B μ)ᵀ - R_BT) * R_B) + (R_BT * R_B - P_hat) := by
      simp only [Matrix.mul_sub, Matrix.sub_mul]; abel
    rw [hdec]
    have htri1 := norm_add_le ((B μ)ᵀ * (B μ - R_B) + ((B μ)ᵀ - R_BT) * R_B) (R_BT * R_B - P_hat)
    have htri2 := norm_add_le ((B μ)ᵀ * (B μ - R_B)) (((B μ)ᵀ - R_BT) * R_B)
    have hrng : α * ε₁ + (α + ε₁) * ε₁ = 2 * α * ε₁ + ε₁ ^ 2 := by ring
    linarith [htri1, htri2, hterm1, hterm2, hmul_err, hrng]
  let subNet := oneSubScaledGramNet ΦB hinB houtB α β ε₁ ε₂
  let R_sub_vec := realizeReluAt subNet (inDim_oneSubScaledGramNet ΦB hinB houtB α β ε₁ ε₂)
    (outDim_oneSubScaledGramNet ΦB hinB houtB α β ε₁ ε₂) μ
  let R_sub := matrVec R_sub_vec
  have hRsub_eq : R_sub = 1 - lam • P_hat := matrVec_realizeReluAt_oneSubScaledGramNet ΦB hinB houtB
    α β ε₁ ε₂ μ
  let η : ℝ := 2 * α * ε₁ + ε₁ ^ 2 + ε₂
  have hη_nn : 0 ≤ η := by positivity
  have hRsub_err : ‖((1 : Matrix (Fin nPOD) (Fin nPOD) ℝ) - lam • ((B μ)ᵀ * B μ)) - R_sub‖ ≤
      lam * η := by
    have hsub_eq : ((1 : Matrix (Fin nPOD) (Fin nPOD) ℝ) - lam • ((B μ)ᵀ * B μ)) - R_sub =
        (-lam) • ((B μ)ᵀ * B μ - P_hat) := by
      rw [hRsub_eq]; ext i j; simp [lam]; ring
    rw [hsub_eq, norm_smul, norm_neg, Real.norm_of_nonneg hlam_pos.le]
    exact mul_le_mul_of_nonneg_left hP_err hlam_pos.le
  have hε₁_1 : ε₁ ≤ ε * β ^ 4 / (24 * α) := min_le_left _ _
  have hε₁_2 : ε₁ ≤ β ^ 2 * Real.sqrt ε / 4 := (min_le_right _ _).trans (min_le_left _ _)
  have hε₁_3 : ε₁ ≤ β ^ 2 / (12 * α) :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hε₁_4 : ε₁ ≤ β / 3 :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have hε₂_1 : ε₂ ≤ β ^ 4 * ε / 12 := min_le_left _ _
  have hε₂_2 : ε₂ ≤ β ^ 2 / 6 := (min_le_right _ _).trans (min_le_left _ _)
  have h2αε₁_eps : 2 * α * ε₁ ≤ ε * β ^ 4 / 12 := by
    have h1 := mul_le_mul_of_nonneg_left hε₁_1 (by positivity : (0 : ℝ) ≤ 2 * α)
    have heq : 2 * α * (ε * β ^ 4 / (24 * α)) = ε * β ^ 4 / 12 := by
      field_simp [hα.ne']; norm_num
    linarith
  have h2αε₁_β : 2 * α * ε₁ ≤ β ^ 2 / 6 := by
    have h1 := mul_le_mul_of_nonneg_left hε₁_3 (by positivity : (0 : ℝ) ≤ 2 * α)
    have heq : 2 * α * (β ^ 2 / (12 * α)) = β ^ 2 / 6 := by
      field_simp [hα.ne']; norm_num
    linarith
  have hε₁sq_eps : ε₁ ^ 2 ≤ β ^ 4 * ε / 16 := by
    have hsq := pow_le_pow_left₀ hε₁_pos.le hε₁_2 2
    have hrhs : (β ^ 2 * Real.sqrt ε / 4) ^ 2 = β ^ 4 * ε / 16 := by
      rw [div_pow, mul_pow, Real.sq_sqrt hε.le]; ring
    linarith
  have hε₁sq_β : ε₁ ^ 2 ≤ β ^ 2 / 9 := by
    have hsq := pow_le_pow_left₀ hε₁_pos.le hε₁_4 2
    linarith [show (β / 3) ^ 2 = β ^ 2 / 9 by ring]
  have hη_le_β : η ≤ β ^ 2 / 2 := by dsimp [η]; linarith
  have hη_lt : η < β ^ 2 := by linarith [sq_pos_of_pos hβ]
  have hη_le_eps : η ≤ ε * β ^ 4 / 4 := by dsimp [η]; linarith
  have hRsub_norm : ‖R_sub‖ ≤ 1 - delta / 2 := by
    have hp := opNorm_perturbation_le_one_sub hβ (hSpec μ hμ) hRsub_err
    have h1 : lam * (β ^ 2 / 2) ≤ lam * (β ^ 2 - η) :=
      mul_le_mul_of_nonneg_left (by linarith) hlam_pos.le
    have hd2 : delta / 2 = lam * (β ^ 2 / 2) := by
      change invGramDelta α β / 2 = invGramScale α β * (β ^ 2 / 2)
      rw [invGramDelta_def]; ring
    linarith
  have hTermIV : ‖((B μ)ᵀ * B μ)⁻¹ - lam • (1 - R_sub)⁻¹‖ ≤ ε / 2 := by
    have hr := opNorm_inv_gram_sub_invGramScale_smul_inv_one_sub_le hβ (hSpec μ hμ)
      hRsub_err hη_nn hη_lt
    have hsub_ge : β ^ 2 / 2 ≤ β ^ 2 - η := by linarith
    have hinv_le : (β ^ 2 - η)⁻¹ ≤ (β ^ 2 / 2)⁻¹ :=
      inv_anti₀ (by positivity) hsub_ge
    have hmul1 : (β ^ 2)⁻¹ * η ≤ (β ^ 2)⁻¹ * (ε * β ^ 4 / 4) :=
      mul_le_mul_of_nonneg_left hη_le_eps (inv_nonneg.mpr (sq_nonneg β))
    have hmul2 : (β ^ 2)⁻¹ * η * (β ^ 2 - η)⁻¹ ≤
        ((β ^ 2)⁻¹ * (ε * β ^ 4 / 4)) * (β ^ 2 / 2)⁻¹ :=
      mul_le_mul hmul1 hinv_le (inv_nonneg.mpr (sub_pos.mpr hη_lt).le) (by positivity)
    have hrhs_eq : ((β ^ 2)⁻¹ * (ε * β ^ 4 / 4)) * (β ^ 2 / 2)⁻¹ = ε / 2 := by
      have hβne : β ≠ 0 := hβ.ne'
      field_simp
      ring
    linarith
  let R_inv := matrVec (realizeReluAt (matInvNet ε₃ (delta / 2) nPOD)
    (inDim_matInvNet ε₃ (delta / 2) nPOD) (outDim_matInvNet ε₃ (delta / 2) nPOD) R_sub_vec)
  have hInv_err : ‖(1 - R_sub)⁻¹ - R_inv‖ ≤ ε₃ := by
    have hm := norm_one_sub_inv_sub_matInvNet_le hnPOD hε₃_pos hε₃_lt.le hd2_pos hd2_lt1 R_sub
      hRsub_norm
    have hvec : vecMat R_sub = R_sub_vec := vecMat_matrVec R_sub_vec
    rw [hvec] at hm
    exact hm
  have hTermV : ‖lam • (1 - R_sub)⁻¹ - lam • R_inv‖ ≤ ε / 2 := by
    rw [← smul_sub, norm_smul, Real.norm_of_nonneg hlam_pos.le]
    have hε₃_eps : ε₃ ≤ ε / (2 * lam) := min_le_left _ _
    calc lam * ‖(1 - R_sub)⁻¹ - R_inv‖
        ≤ lam * ε₃ := mul_le_mul_of_nonneg_left hInv_err hlam_pos.le
      _ ≤ lam * (ε / (2 * lam)) := mul_le_mul_of_nonneg_left hε₃_eps hlam_pos.le
      _ = ε / 2 := by field_simp [hlam_pos.ne']
  rw [matrVec_realizeReluAt_invGramNet]
  have htri : ((B μ)ᵀ * B μ)⁻¹ - lam • R_inv =
      (((B μ)ᵀ * B μ)⁻¹ - lam • (1 - R_sub)⁻¹) + (lam • (1 - R_sub)⁻¹ - lam • R_inv) := by
    abel
  change ‖((B μ)ᵀ * B μ)⁻¹ - lam • R_inv‖ ≤ ε
  rw [htri]
  exact (norm_add_le _ _).trans (by linarith [hTermIV, hTermV])

private noncomputable def invGramC1 (K α β : ℝ) : ℝ :=
  Real.logb 2 (max 8 (2 * K * invGramScale α β)) / 2 + 1

private noncomputable def invGramC2 (K β : ℝ) : ℝ :=
  Real.logb 2 (max 12 (max (12 * K / β ^ 4) (6 / β ^ 2))) / 2 + 1

private noncomputable def invGramM3 (K α β : ℝ) : ℝ :=
  invLevelConst (max 8 (2 * K * invGramScale α β)) (invGramDelta α β / 2)

private noncomputable def invGramC3 (K α β : ℝ) : ℝ :=
  Real.logb 2 (invGramM3 K α β) + 2

private noncomputable def invGramZmax (α β : ℝ) : ℝ :=
  max 1 (α + max (β ^ 2 / (12 * α)) (β / 3))

private noncomputable def invGramD1 (K α β : ℝ) : ℝ :=
  cInv * invGramC3 K α β *
    (invGramC1 K α β + Real.logb 2 (2 / invGramDelta α β) / 2 + invGramC3 K α β + 1 / 2)

private noncomputable def invGramD2 (K α β : ℝ) : ℝ :=
  cMult * (invGramC2 K β + 3 / 2 + Real.logb 2 (invGramZmax α β) / 2)

private noncomputable def invGramP1 (K α β : ℝ) : ℝ :=
  2 * cInv * invGramM3 K α β * invGramC3 K α β *
    (invGramC1 K α β + Real.logb 2 (2 / invGramDelta α β) / 2 + invGramC3 K α β + 1)

private lemma invGramC1_pos (K α β : ℝ) : 1 ≤ invGramC1 K α β := by
  have : 0 ≤ Real.logb 2 (max 8 (2 * K * invGramScale α β)) :=
    Real.logb_nonneg (by norm_num) (by norm_num)
  dsimp [invGramC1]; linarith

private lemma invGramC2_pos (K β : ℝ) : 1 ≤ invGramC2 K β := by
  have : 0 ≤ Real.logb 2 (max 12 (max (12 * K / β ^ 4) (6 / β ^ 2))) :=
    Real.logb_nonneg (by norm_num) (by norm_num)
  dsimp [invGramC2]; linarith

private lemma invGramM3_ge2 (K α β : ℝ) : 2 ≤ invGramM3 K α β :=
  two_le_invLevelConst _ _

private lemma invGramC3_ge3 (K α β : ℝ) : 3 ≤ invGramC3 K α β := by
  have h1 : 1 ≤ Real.logb 2 (invGramM3 K α β) := by
    rw [← Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)]
    exact Real.logb_le_logb_of_le (by norm_num) (by norm_num) (invGramM3_ge2 K α β)
  dsimp [invGramC3]; linarith

private lemma invGramZmax_ge1 (α β : ℝ) : 1 ≤ invGramZmax α β := le_max_left _ _

private lemma invGramD1_pos {K α β : ℝ} (hβ : 0 < β) (hβα : β < α) : 0 < invGramD1 K α β := by
  have hdel := invGramDelta_mem_Ioo hβ hβα
  have h2d : 0 ≤ Real.logb 2 (2 / invGramDelta α β) / 2 := by
    have h4 : 1 ≤ 2 / invGramDelta α β := by rw [le_div_iff₀ hdel.1]; linarith [hdel.2]
    exact div_nonneg (Real.logb_nonneg (by norm_num) h4) (by norm_num)
  have hcI := cInv_pos
  have hc1 := invGramC1_pos K α β
  have hc3 := invGramC3_ge3 K α β
  dsimp [invGramD1]
  exact mul_pos (mul_pos hcI (by linarith)) (by linarith)

private lemma invGramD2_pos (K α β : ℝ) : 0 < invGramD2 K α β := by
  have hcM := cMult_pos
  have hc2 := invGramC2_pos K β
  have hZ : 0 ≤ Real.logb 2 (invGramZmax α β) / 2 :=
    div_nonneg (Real.logb_nonneg (by norm_num) (invGramZmax_ge1 α β)) (by norm_num)
  dsimp [invGramD2]
  exact mul_pos hcM (by linarith)

private lemma invGramP1_pos {K α β : ℝ} (hβ : 0 < β) (hβα : β < α) : 0 < invGramP1 K α β := by
  have hdel := invGramDelta_mem_Ioo hβ hβα
  have h2d : 0 ≤ Real.logb 2 (2 / invGramDelta α β) / 2 := by
    have h4 : 1 ≤ 2 / invGramDelta α β := by rw [le_div_iff₀ hdel.1]; linarith [hdel.2]
    exact div_nonneg (Real.logb_nonneg (by norm_num) h4) (by norm_num)
  have hcI := cInv_pos
  have hM3 := invGramM3_ge2 K α β
  have hc1 := invGramC1_pos K α β
  have hc3 := invGramC3_ge3 K α β
  dsimp [invGramP1]
  exact mul_pos (mul_pos (mul_pos (by linarith) (by linarith)) (by linarith)) (by linarith)

/-- Rescaled $(K, \alpha, \beta)$-dependent constant bounding the additive depth overhead of
`invGramNet ΦB hinB houtB α β η` when `1 / η ≤ K * (1 / ε)`. -/
noncomputable def cInvGramDepthK (K α β : ℝ) : ℝ :=
  invGramD1 K α β + invGramD2 K α β

/-- Rescaled $(K, \alpha, \beta)$-dependent constant bounding the nonzero parameter overhead of
`invGramNet ΦB hinB houtB α β η` when `1 / η ≤ K * (1 / ε)`. -/
noncomputable def cInvGramParamK (K α β : ℝ) : ℝ :=
  2 * invGramP1 K α β + 3 * invGramD2 K α β + 2

/-- $(\alpha, \beta)$-dependent constant $C_L^B > 0$ bounding the additive depth overhead of
`invGramNet` in Proposition 3. -/
noncomputable def cInvGramDepth (α β : ℝ) : ℝ :=
  cInvGramDepthK 1 α β

/-- $(\alpha, \beta)$-dependent constant $C_M^B > 0$ bounding the nonzero parameter overhead of
`invGramNet` in Proposition 3. -/
noncomputable def cInvGramParam (α β : ℝ) : ℝ :=
  cInvGramParamK 1 α β

lemma cInvGramDepthK_pos {K α β : ℝ} (hβ : 0 < β) (hβα : β < α) :
    0 < cInvGramDepthK K α β :=
  add_pos (invGramD1_pos hβ hβα) (invGramD2_pos K α β)

lemma cInvGramParamK_pos {K α β : ℝ} (hβ : 0 < β) (hβα : β < α) :
    0 < cInvGramParamK K α β := by
  have hp := invGramP1_pos (K := K) hβ hβα
  have hd := invGramD2_pos K α β
  dsimp [cInvGramParamK]; linarith

lemma cInvGramDepth_pos {α β : ℝ} (hβ : 0 < β) (hβα : β < α) :
    0 < cInvGramDepth α β :=
  cInvGramDepthK_pos hβ hβα

lemma cInvGramParam_pos {α β : ℝ} (hβ : 0 < β) (hβα : β < α) :
    0 < cInvGramParam α β :=
  cInvGramParamK_pos hβ hβα

private lemma invGramNet_sub_bounds {K α β ε η : ℝ} {nPOD N : ℕ}
    (hβ : 0 < β) (hβα : β < α) (hε₀ : 0 < ε) (hε₁ : ε < 1 / 4)
    (hη₀ : 0 < η) (hK : 1 ≤ K) (hinv_η : 1 / η ≤ K * (1 / ε))
    (hnPOD : 1 ≤ nPOD) (hnPOD_le : nPOD ≤ N) :
    let x := Real.logb 2 (1 / ε)
    let ll := Real.logb 2 x
    let invNet := matInvNet (invGramEps3 η α β) (invGramDelta α β / 2) nPOD
    let mulNet := matMulNet (α + invGramEps1 η α β) (invGramEps2 η β) nPOD N nPOD
    (invNet.length : ℝ) ≤ invGramD1 K α β * ll * (x + Real.logb 2 (nPOD : ℝ)) ∧
      (nnzCount invNet : ℝ) ≤
        invGramP1 K α β *
          ((nPOD : ℝ) ^ 2 * x * (ll + (nPOD : ℝ)) * (x + Real.logb 2 (nPOD : ℝ))) ∧
      (mulNet.length : ℝ) ≤
        invGramD2 K α β * (ll * (x + Real.logb 2 (nPOD : ℝ)) + Real.logb 2 (N : ℝ)) ∧
      (nnzCount mulNet : ℝ) ≤
        invGramD2 K α β * ((N : ℝ) * (nPOD : ℝ) ^ 2 * (x + Real.logb 2 (N : ℝ))) := by
  intro x ll invNet mulNet
  have hN : 1 ≤ N := hnPOD.trans hnPOD_le
  have hα : 0 < α := hβ.trans hβα
  have hK_nn : 0 ≤ K := by linarith
  have hdel := invGramDelta_mem_Ioo hβ hβα
  have hd2_pos : 0 < invGramDelta α β / 2 := by linarith [hdel.1]
  have hd2_lt1 : invGramDelta α β / 2 < 1 := by linarith [hdel.2]
  have hx2 : 2 < x := two_lt_logb_one_div hε₀ hε₁
  have hll1 : 1 < ll := one_lt_logb_logb_one_div hε₀ hε₁
  have hb : (1 : ℝ) < 2 := by norm_num
  have hlogn_nn : 0 ≤ Real.logb 2 (nPOD : ℝ) := Real.logb_nonneg hb (by exact_mod_cast hnPOD)
  have hlogN_nn : 0 ≤ Real.logb 2 (N : ℝ) := Real.logb_nonneg hb (by exact_mod_cast hN)
  have hll_le_x : ll ≤ x := logb_two_le_self (by linarith)
  have hn_one : (1 : ℝ) ≤ (nPOD : ℝ) := by exact_mod_cast hnPOD
  have hN_one : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hN_pos : (0 : ℝ) < (N : ℝ) := lt_of_lt_of_le zero_lt_one hN_one
  have hn_pos : (0 : ℝ) < (nPOD : ℝ) := lt_of_lt_of_le zero_lt_one hn_one
  have hlogn_le_N : Real.logb 2 (nPOD : ℝ) ≤ Real.logb 2 (N : ℝ) :=
    Real.logb_le_logb_of_le hb hn_pos (by exact_mod_cast hnPOD_le)
  let K₃ := max 8 (2 * K * invGramScale α β)
  let K₂ := max 12 (max (12 * K / β ^ 4) (6 / β ^ 2))
  let M₃ := invGramM3 K α β
  let c₃ := invGramC3 K α β
  let c₁ := invGramC1 K α β
  let c₂ := invGramC2 K β
  let ε₃ := invGramEps3 η α β
  let delta := invGramDelta α β
  have hε₃_pos : 0 < ε₃ := invGramEps3_pos hη₀ hβ
  have hε₃_lt : ε₃ < 1 / 4 := invGramEps3_lt_quarter η α β
  have hK₃_ge8 : 8 ≤ K₃ := le_max_left _ _
  have hK₃_ge1 : 1 ≤ K₃ := by linarith
  have hlam_pos : 0 < invGramScale α β := invGramScale_pos hβ
  have hinv₃ : 1 / ε₃ ≤ K₃ * (1 / ε) := by
    dsimp [ε₃, invGramEps3]
    rw [one_div]
    rcases le_total (η / (2 * invGramScale α β)) (1 / 8) with hle | hge
    · rw [min_eq_left hle, inv_div]
      calc 2 * invGramScale α β / η = (2 * invGramScale α β) * (1 / η) := by ring
        _ ≤ (2 * invGramScale α β) * (K * (1 / ε)) :=
          mul_le_mul_of_nonneg_left hinv_η (by positivity)
        _ = (2 * K * invGramScale α β) * (1 / ε) := by ring
        _ ≤ K₃ * (1 / ε) := mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
    · rw [min_eq_right hge]
      have h4_le : (4 : ℝ) < 1 / ε := by rw [lt_div_iff₀ hε₀]; linarith
      calc ((1 / 8 : ℝ)⁻¹) = 8 := by norm_num
        _ ≤ 8 * (1 / ε) := by nlinarith
        _ ≤ K₃ * (1 / ε) := mul_le_mul_of_nonneg_right hK₃_ge8 (by positivity)
  obtain ⟨hl₃_raw, hpow₃_raw⟩ := invIterLevel_and_pow_le hε₀ hε₁ hε₃_pos (by linarith)
    hd2_pos hd2_lt1 hK₃_ge1 hinv₃
  have hl₃ : (invIterLevel ε₃ (delta / 2) : ℝ) ≤ c₃ * ll := hl₃_raw
  have hpow₃ : (2 : ℝ) ^ invIterLevel ε₃ (delta / 2) ≤ 2 * M₃ * x := hpow₃_raw
  have hlogε₃ : Real.logb 2 (1 / ε₃) ≤ c₁ * x :=
    logb_one_div_le_mul_of_le hε₀ hε₁ hε₃_pos hK₃_ge1 hinv₃
  have h2d_ge4 : 4 ≤ 2 / delta := by rw [le_div_iff₀ hdel.1]; linarith [hdel.2]
  have hlog_del : Real.logb 2 (1 / (delta / 2)) ≤ (Real.logb 2 (2 / delta) / 2) * x := by
    rw [show (1 : ℝ) / (delta / 2) = 2 / delta by ring]
    exact real_logb_max_le_mul_logb_one_div hε₀ hε₁ (by linarith)
  have hM3_ge2 : 2 ≤ M₃ := invGramM3_ge2 K α β
  have hc₃_ge3 : 3 ≤ c₃ := invGramC3_ge3 K α β
  have hc₁_ge1 : 1 ≤ c₁ := invGramC1_pos K α β
  have hl₃_le_c₃x : (invIterLevel ε₃ (delta / 2) : ℝ) ≤ c₃ * x :=
    hl₃.trans (mul_le_mul_of_nonneg_left hll_le_x (by linarith))
  let F := c₁ + Real.logb 2 (2 / delta) / 2 + c₃ + 1 / 2
  have hF_ge : 1 ≤ F := by
    have hlogd_nn : 0 ≤ Real.logb 2 (2 / delta) / 2 :=
      div_nonneg (Real.logb_nonneg hb (by linarith)) (by norm_num)
    dsimp [F]; linarith
  have hΛ₃_le : Real.logb 2 (1 / ε₃) + Real.logb 2 (1 / (delta / 2)) + Real.logb 2 (nPOD : ℝ) +
      (invIterLevel ε₃ (delta / 2) : ℝ) ≤ F * (x + Real.logb 2 (nPOD : ℝ)) := by
    have hsum3 : Real.logb 2 (1 / ε₃) + Real.logb 2 (1 / (delta / 2)) +
        (invIterLevel ε₃ (delta / 2) : ℝ) ≤ F * x := by
      have hFx : (c₁ + Real.logb 2 (2 / delta) / 2 + c₃) * x ≤ F * x :=
        mul_le_mul_of_nonneg_right (by dsimp [F]; linarith) (by linarith)
      linarith [hlogε₃, hlog_del, hl₃_le_c₃x]
    have hn_bound : Real.logb 2 (nPOD : ℝ) ≤ F * Real.logb 2 (nPOD : ℝ) :=
      le_mul_of_one_le_left hlogn_nn hF_ge
    linarith [hsum3, hn_bound]
  have hinv_len_raw := length_matInvNet_le hnPOD hε₃_pos hε₃_lt.le hd2_pos hd2_lt1
  have hinv_nnz_raw := nnzCount_matInvNet_le hnPOD hε₃_pos hε₃_lt.le hd2_pos hd2_lt1
  have hΛ_nn : 0 ≤ Real.logb 2 (1 / ε₃) + Real.logb 2 (1 / (delta / 2)) +
      Real.logb 2 (nPOD : ℝ) + (invIterLevel ε₃ (delta / 2) : ℝ) := by
    have h1 : 0 ≤ Real.logb 2 (1 / ε₃) :=
      Real.logb_nonneg hb (one_le_one_div hε₃_pos (by linarith))
    have h2 : 0 ≤ Real.logb 2 (1 / (delta / 2)) :=
      Real.logb_nonneg hb (one_le_one_div hd2_pos hd2_lt1.le)
    have h3 : (0 : ℝ) ≤ (invIterLevel ε₃ (delta / 2) : ℝ) := Nat.cast_nonneg _
    linarith
  have hinv_len : (invNet.length : ℝ) ≤ invGramD1 K α β * ll * (x + Real.logb 2 (nPOD : ℝ)) := by
    have hcI := cInv_pos
    have hm1 : cInv * (invIterLevel ε₃ (delta / 2) : ℝ) ≤ cInv * (c₃ * ll) :=
      mul_le_mul_of_nonneg_left hl₃ hcI.le
    have hm2 := mul_le_mul hm1 hΛ₃_le hΛ_nn (by positivity)
    have hrng : cInv * (c₃ * ll) * (F * (x + Real.logb 2 (nPOD : ℝ))) =
        invGramD1 K α β * ll * (x + Real.logb 2 (nPOD : ℝ)) := by
      dsimp [invGramD1, F, c₃, c₁, M₃, delta]; ring
    exact hinv_len_raw.trans (hm2.trans hrng.le)
  have hinv_nnz : (nnzCount invNet : ℝ) ≤
      invGramP1 K α β *
        ((nPOD : ℝ) ^ 2 * x * (ll + (nPOD : ℝ)) * (x + Real.logb 2 (nPOD : ℝ))) := by
    have hcI := cInv_pos
    have hn_add_l : (nPOD : ℝ) + (invIterLevel ε₃ (delta / 2) : ℝ) ≤ c₃ * (ll + (nPOD : ℝ)) := by
      have hnc : (nPOD : ℝ) ≤ c₃ * (nPOD : ℝ) := le_mul_of_one_le_left (by linarith) (by linarith)
      have hlc : (invIterLevel ε₃ (delta / 2) : ℝ) ≤ c₃ * ll := hl₃
      linarith
    have hpow_mul_n2 : cInv * (2 : ℝ) ^ invIterLevel ε₃ (delta / 2) * (nPOD : ℝ) ^ 2 *
        ((nPOD : ℝ) + (invIterLevel ε₃ (delta / 2) : ℝ)) ≤
        2 * cInv * M₃ * c₃ * ((nPOD : ℝ) ^ 2 * x * (ll + (nPOD : ℝ))) := by
      have hp1 : cInv * (2 : ℝ) ^ invIterLevel ε₃ (delta / 2) ≤ cInv * (2 * M₃ * x) :=
        mul_le_mul_of_nonneg_left hpow₃ hcI.le
      have hp2 : cInv * (2 : ℝ) ^ invIterLevel ε₃ (delta / 2) * (nPOD : ℝ) ^ 2 ≤
          2 * cInv * M₃ * x * (nPOD : ℝ) ^ 2 := by
        have h := mul_le_mul_of_nonneg_right hp1 (sq_nonneg (nPOD : ℝ))
        linarith
      have hp3 := mul_le_mul hp2 hn_add_l (by positivity) (by positivity)
      calc cInv * (2 : ℝ) ^ invIterLevel ε₃ (delta / 2) * (nPOD : ℝ) ^ 2 *
            ((nPOD : ℝ) + (invIterLevel ε₃ (delta / 2) : ℝ))
          ≤ 2 * cInv * M₃ * x * (nPOD : ℝ) ^ 2 * (c₃ * (ll + (nPOD : ℝ))) := hp3
        _ = 2 * cInv * M₃ * c₃ * ((nPOD : ℝ) ^ 2 * x * (ll + (nPOD : ℝ))) := by ring
    have hΛ₃_le' : Real.logb 2 (1 / ε₃) + Real.logb 2 (1 / (delta / 2)) + Real.logb 2 (nPOD : ℝ) +
        (invIterLevel ε₃ (delta / 2) : ℝ) ≤
        (F + 1 / 2) * (x + Real.logb 2 (nPOD : ℝ)) := by
      have h0 : 0 ≤ (1 / 2 : ℝ) * (x + Real.logb 2 (nPOD : ℝ)) := by linarith
      calc Real.logb 2 (1 / ε₃) + Real.logb 2 (1 / (delta / 2)) + Real.logb 2 (nPOD : ℝ) +
            (invIterLevel ε₃ (delta / 2) : ℝ)
          ≤ F * (x + Real.logb 2 (nPOD : ℝ)) := hΛ₃_le
        _ ≤ (F + 1 / 2) * (x + Real.logb 2 (nPOD : ℝ)) := by linarith
    have hmul := mul_le_mul hpow_mul_n2 hΛ₃_le' hΛ_nn (by positivity)
    have hrng : 2 * cInv * M₃ * c₃ * ((nPOD : ℝ) ^ 2 * x * (ll + (nPOD : ℝ))) *
          ((F + 1 / 2) * (x + Real.logb 2 (nPOD : ℝ))) =
        invGramP1 K α β * ((nPOD : ℝ) ^ 2 * x * (ll + (nPOD : ℝ)) *
          (x + Real.logb 2 (nPOD : ℝ))) := by
      dsimp [invGramP1, F, c₃, c₁, M₃, delta]; ring
    exact hinv_nnz_raw.trans (hmul.trans hrng.le)
  let ε₁ := invGramEps1 η α β
  let ε₂ := invGramEps2 η β
  have hε₁_pos : 0 < ε₁ := invGramEps1_pos hη₀ hα hβ
  have hε₂_pos : 0 < ε₂ := invGramEps2_pos hη₀ hβ
  have hε₂_half : ε₂ ≤ 1 / 2 := invGramEps2_le_half η β
  have hK₂_ge12 : 12 ≤ K₂ := le_max_left _ _
  have hK₂_ge1 : 1 ≤ K₂ := by linarith
  have hinv₂ : 1 / ε₂ ≤ K₂ * (1 / ε) := by
    dsimp [ε₂, invGramEps2]
    rw [one_div]
    rcases le_total (β ^ 4 * η / 12) (min (β ^ 2 / 6) (1 / 2)) with h1 | h23
    · rw [min_eq_left h1, inv_div]
      calc 12 / (β ^ 4 * η) = (12 / β ^ 4) * (1 / η) := by ring
        _ ≤ (12 / β ^ 4) * (K * (1 / ε)) := mul_le_mul_of_nonneg_left hinv_η (by positivity)
        _ = (12 * K / β ^ 4) * (1 / ε) := by ring
        _ ≤ K₂ * (1 / ε) :=
          mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_right _ _)) (by positivity)
    · rw [min_eq_right h23]
      rcases le_total (β ^ 2 / 6) (1 / 2) with h2 | h3
      · rw [min_eq_left h2, inv_div]
        have h4 : (1 : ℝ) ≤ 1 / ε := by rw [le_div_iff₀ hε₀]; linarith
        have hb2 : 0 ≤ 6 / β ^ 2 := by positivity
        calc 6 / β ^ 2 ≤ (6 / β ^ 2) * (1 / ε) := le_mul_of_one_le_right hb2 h4
          _ ≤ K₂ * (1 / ε) :=
            mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_right _ _)) (by positivity)
      · rw [min_eq_right h3]
        have h4 : (1 : ℝ) ≤ 1 / ε := by rw [le_div_iff₀ hε₀]; linarith
        calc ((1 / 2 : ℝ)⁻¹) = 2 := by norm_num
          _ ≤ 12 * 1 := by norm_num
          _ ≤ 12 * (1 / ε) := mul_le_mul_of_nonneg_left h4 (by norm_num)
          _ ≤ K₂ * (1 / ε) := mul_le_mul_of_nonneg_right hK₂_ge12 (by positivity)
  have hlogε₂ : Real.logb 2 (1 / ε₂) ≤ c₂ * x :=
    logb_one_div_le_mul_of_le hε₀ hε₁ hε₂_pos hK₂_ge1 hinv₂
  have hε₁_max : ε₁ ≤ max (β ^ 2 / (12 * α)) (β / 3) := by
    have h3 : ε₁ ≤ β ^ 2 / (12 * α) :=
      (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
    exact h3.trans (le_max_left _ _)
  let Zmax := invGramZmax α β
  have hZmax_ge1 : 1 ≤ Zmax := invGramZmax_ge1 α β
  have hZ_pos : 0 < α + ε₁ := add_pos hα hε₁_pos
  have hZ_le : max 1 (α + ε₁) ≤ Zmax :=
    max_le hZmax_ge1 ((add_le_add_right hε₁_max α).trans (le_max_right _ _))
  have hlogZ : Real.logb 2 (max 1 (α + ε₁)) ≤ (Real.logb 2 Zmax / 2) * x :=
    (Real.logb_le_logb_of_le hb (by positivity) hZ_le).trans
      (real_logb_max_le_mul_logb_one_div hε₀ hε₁ hZmax_ge1)
  have hdim_eq : Real.logb 2 ((N : ℝ) * Real.sqrt ((nPOD * nPOD : ℕ) : ℝ)) =
      Real.logb 2 (N : ℝ) + Real.logb 2 (nPOD : ℝ) := by
    have hsq : Real.sqrt ((nPOD * nPOD : ℕ) : ℝ) = (nPOD : ℝ) := by
      rw [Nat.cast_mul, ← sq, Real.sqrt_sq hn_pos.le]
    rw [hsq, Real.logb_mul hN_pos.ne' hn_pos.ne']
  have hc₂_ge1 : 1 ≤ c₂ := invGramC2_pos K β
  have hZ_nn : 0 ≤ Real.logb 2 Zmax / 2 :=
    div_nonneg (Real.logb_nonneg hb hZmax_ge1) (by norm_num)
  let G := c₂ + 3 / 2 + Real.logb 2 Zmax / 2
  have hG_ge2 : 2 ≤ G := by dsimp [G]; linarith
  have hmul_arg : Real.logb 2 (1 / ε₂) +
      Real.logb 2 ((N : ℝ) * Real.sqrt ((nPOD * nPOD : ℕ) : ℝ)) +
      Real.logb 2 (max 1 (α + ε₁)) ≤
      (c₂ + Real.logb 2 Zmax / 2) * x + Real.logb 2 (N : ℝ) + Real.logb 2 (nPOD : ℝ) := by
    rw [hdim_eq]; linarith
  have hmul_arg_len : Real.logb 2 (1 / ε₂) +
      Real.logb 2 ((N : ℝ) * Real.sqrt ((nPOD * nPOD : ℕ) : ℝ)) +
      Real.logb 2 (max 1 (α + ε₁)) ≤
      G * (ll * (x + Real.logb 2 (nPOD : ℝ)) + Real.logb 2 (N : ℝ)) := by
    have h1 : (c₂ + Real.logb 2 Zmax / 2) * x ≤ G * (ll * x) := by
      have hllx : x ≤ ll * x := le_mul_of_one_le_left (by linarith) hll1.le
      have hGz : c₂ + Real.logb 2 Zmax / 2 ≤ G := by dsimp [G]; linarith
      calc (c₂ + Real.logb 2 Zmax / 2) * x
          ≤ G * x := mul_le_mul_of_nonneg_right hGz (by linarith)
        _ ≤ G * (ll * x) := mul_le_mul_of_nonneg_left hllx (by linarith)
    have h2 : Real.logb 2 (nPOD : ℝ) ≤ G * (ll * Real.logb 2 (nPOD : ℝ)) := by
      have hGll : 1 ≤ G * ll := one_le_mul_of_one_le_of_one_le (by linarith) hll1.le
      calc Real.logb 2 (nPOD : ℝ) ≤ (G * ll) * Real.logb 2 (nPOD : ℝ) :=
            le_mul_of_one_le_left hlogn_nn hGll
        _ = G * (ll * Real.logb 2 (nPOD : ℝ)) := by ring
    have h3 : Real.logb 2 (N : ℝ) ≤ G * Real.logb 2 (N : ℝ) :=
      le_mul_of_one_le_left hlogN_nn (by linarith)
    linarith [hmul_arg]
  have hmul_arg_nnz : Real.logb 2 (1 / ε₂) +
      Real.logb 2 ((N : ℝ) * Real.sqrt ((nPOD * nPOD : ℕ) : ℝ)) +
      Real.logb 2 (max 1 (α + ε₁)) ≤ G * (x + Real.logb 2 (N : ℝ)) := by
    have h2 : (c₂ + Real.logb 2 Zmax / 2) * x ≤ G * x :=
      mul_le_mul_of_nonneg_right (by dsimp [G]; linarith) (by linarith)
    have h3 : 2 * Real.logb 2 (N : ℝ) ≤ G * Real.logb 2 (N : ℝ) :=
      mul_le_mul_of_nonneg_right hG_ge2 hlogN_nn
    linarith [hmul_arg, hlogn_le_N]
  have hcM := cMult_pos
  have hmul_len : (mulNet.length : ℝ) ≤
      invGramD2 K α β * (ll * (x + Real.logb 2 (nPOD : ℝ)) + Real.logb 2 (N : ℝ)) := by
    have hm0 := length_matMulNet_le hnPOD hN hnPOD hZ_pos hε₂_pos hε₂_half
    have h1 := hm0.trans (mul_le_mul_of_nonneg_left hmul_arg_len hcM.le)
    have h2 : cMult * (G * (ll * (x + Real.logb 2 (nPOD : ℝ)) + Real.logb 2 (N : ℝ))) =
        invGramD2 K α β * (ll * (x + Real.logb 2 (nPOD : ℝ)) + Real.logb 2 (N : ℝ)) := by
      dsimp [invGramD2, G, c₂, Zmax]; ring
    exact h1.trans h2.le
  have hmul_nnz : (nnzCount mulNet : ℝ) ≤
      invGramD2 K α β * ((N : ℝ) * (nPOD : ℝ) ^ 2 * (x + Real.logb 2 (N : ℝ))) := by
    have hm0 := nnzCount_matMulNet_le hnPOD hN hnPOD hZ_pos hε₂_pos hε₂_half
    have hdim_cast : ((nPOD * N * nPOD : ℕ) : ℝ) = (N : ℝ) * (nPOD : ℝ) ^ 2 := by
      push_cast; ring
    rw [hdim_cast] at hm0
    have h1 := hm0.trans (mul_le_mul_of_nonneg_left hmul_arg_nnz (by positivity))
    have h2 : cMult * ((N : ℝ) * (nPOD : ℝ) ^ 2) * (G * (x + Real.logb 2 (N : ℝ))) =
        invGramD2 K α β * ((N : ℝ) * (nPOD : ℝ) ^ 2 * (x + Real.logb 2 (N : ℝ))) := by
      dsimp [invGramD2, G, c₂, Zmax]; ring
    exact h1.trans h2.le
  exact ⟨hinv_len, hinv_nnz, hmul_len, hmul_nnz⟩

/-- Rescaled depth bound for `invGramNet ΦB hinB houtB α β η` whenever `1 / η ≤ K * (1 / ε)` with
`ε ∈ (0, 1/4)`, valid even when `η ≥ 1/4`. -/
theorem length_invGramNet_rescaled_le {p N nPOD : ℕ} (ΦB : NeuralNetwork.ANN)
    (hinB : ΦB.inDim = p) (houtB : ΦB.outDim = N * nPOD)
    {K α β ε η : ℝ} (hβ : 0 < β) (hβα : β < α) (hε₀ : 0 < ε) (hε₁ : ε < 1 / 4)
    (hη₀ : 0 < η) (hK : 1 ≤ K) (hinv_η : 1 / η ≤ K * (1 / ε))
    (hnPOD : 1 ≤ nPOD) (hnPOD_le : nPOD ≤ N) :
    ((invGramNet ΦB hinB houtB α β η).length : ℝ) ≤
      cInvGramDepthK K α β * Real.logb 2 (Real.logb 2 (1 / ε)) *
        (Real.logb 2 (1 / ε) + Real.logb 2 (nPOD : ℝ)) +
      cInvGramDepthK K α β * Real.logb 2 (N : ℝ) + (ΦB.length : ℝ) := by
  obtain ⟨hinv_len, _, hmul_len, _⟩ :=
    invGramNet_sub_bounds hβ hβα hε₀ hε₁ hη₀ hK hinv_η hnPOD hnPOD_le
  have hlen : ((invGramNet ΦB hinB houtB α β η).length : ℝ) =
      ((matInvNet (invGramEps3 η α β) (invGramDelta α β / 2) nPOD).length : ℝ) +
        ((matMulNet (α + invGramEps1 η α β) (invGramEps2 η β) nPOD N nPOD).length : ℝ) +
        (ΦB.length : ℝ) := by
    exact_mod_cast length_invGramNet ΦB hinB houtB α β η
  let x := Real.logb 2 (1 / ε)
  let ll := Real.logb 2 x
  have hlogN : 0 ≤ Real.logb 2 (N : ℝ) :=
    Real.logb_nonneg (by norm_num) (by exact_mod_cast (hnPOD.trans hnPOD_le))
  have hD1_nn : 0 ≤ invGramD1 K α β := (invGramD1_pos hβ hβα).le
  change ((invGramNet ΦB hinB houtB α β η).length : ℝ) ≤
    cInvGramDepthK K α β * ll * (x + Real.logb 2 (nPOD : ℝ)) +
      cInvGramDepthK K α β * Real.logb 2 (N : ℝ) + (ΦB.length : ℝ)
  rw [hlen, cInvGramDepthK]
  have h1 : invGramD1 K α β * ll * (x + Real.logb 2 (nPOD : ℝ)) +
      invGramD2 K α β * (ll * (x + Real.logb 2 (nPOD : ℝ)) + Real.logb 2 (N : ℝ)) ≤
      (invGramD1 K α β + invGramD2 K α β) * ll * (x + Real.logb 2 (nPOD : ℝ)) +
      (invGramD1 K α β + invGramD2 K α β) * Real.logb 2 (N : ℝ) := by
    have hAN : 0 ≤ invGramD1 K α β * Real.logb 2 (N : ℝ) := mul_nonneg hD1_nn hlogN
    linarith
  linarith [hinv_len, hmul_len, h1]

/-- Depth bound for `invGramNet` in Proposition 3. -/
theorem length_invGramNet_le {p N nPOD : ℕ} (ΦB : NeuralNetwork.ANN)
    (hinB : ΦB.inDim = p) (houtB : ΦB.outDim = N * nPOD)
    {α β ε : ℝ} (hβ : 0 < β) (hβα : β < α) (hε₀ : 0 < ε) (hε₁ : ε < 1 / 4)
    (hnPOD : 1 ≤ nPOD) (hnPOD_le : nPOD ≤ N) :
    ((invGramNet ΦB hinB houtB α β ε).length : ℝ) ≤
      cInvGramDepth α β * Real.logb 2 (Real.logb 2 (1 / ε)) *
        (Real.logb 2 (1 / ε) + Real.logb 2 (nPOD : ℝ)) +
      cInvGramDepth α β * Real.logb 2 (N : ℝ) + (ΦB.length : ℝ) :=
  length_invGramNet_rescaled_le ΦB hinB houtB hβ hβα hε₀ hε₁ hε₀ le_rfl (by linarith) hnPOD hnPOD_le

/-- Sharp rescaled nonzero $\ell_0$ parameter bound for `invGramNet ΦB hinB houtB α β η` with
coefficient `4 * nnzCount ΦB` whenever `1 / η ≤ K * (1 / ε)` and `ε ∈ (0, 1/4)`. -/
theorem nnzCount_invGramNet_rescaled_le {p N nPOD : ℕ} (ΦB : NeuralNetwork.ANN)
    (hinB : ΦB.inDim = p) (houtB : ΦB.outDim = N * nPOD)
    {K α β ε η : ℝ} (hβ : 0 < β) (hβα : β < α) (hε₀ : 0 < ε) (hε₁ : ε < 1 / 4)
    (hη₀ : 0 < η) (hK : 1 ≤ K) (hinv_η : 1 / η ≤ K * (1 / ε))
    (hnPOD : 1 ≤ nPOD) (hnPOD_le : nPOD ≤ N) :
    (nnzCount (invGramNet ΦB hinB houtB α β η) : ℝ) ≤
      cInvGramParamK K α β * (nPOD : ℝ) ^ 2 * Real.logb 2 (1 / ε) *
        (Real.logb 2 (Real.logb 2 (1 / ε)) + (nPOD : ℝ)) *
        (Real.logb 2 (1 / ε) + Real.logb 2 (nPOD : ℝ)) +
      cInvGramParamK K α β * (N : ℝ) * (nPOD : ℝ) ^ 2 *
        (Real.logb 2 (1 / ε) + Real.logb 2 (N : ℝ)) + 4 * (nnzCount ΦB : ℝ) := by
  obtain ⟨_, hinv_nnz, _, hmul_nnz⟩ :=
    invGramNet_sub_bounds hβ hβα hε₀ hε₁ hη₀ hK hinv_η hnPOD hnPOD_le
  have hnnz := (Nat.cast_le (α := ℝ)).mpr (nnzCount_invGramNet_le ΦB hinB houtB hnPOD
    (hnPOD.trans hnPOD_le) α β η)
  simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] at hnnz
  have hN : 1 ≤ N := hnPOD.trans hnPOD_le
  let x := Real.logb 2 (1 / ε)
  let ll := Real.logb 2 x
  have hx2 : 2 < x := two_lt_logb_one_div hε₀ hε₁
  have hll1 : 1 < ll := one_lt_logb_logb_one_div hε₀ hε₁
  have hlogN : 0 ≤ Real.logb 2 (N : ℝ) := Real.logb_nonneg (by norm_num) (by exact_mod_cast hN)
  have hn_one : (1 : ℝ) ≤ (nPOD : ℝ) := by exact_mod_cast hnPOD
  have hN_one : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hn_term : 2 * (nPOD : ℝ) ≤ 2 * (N : ℝ) * (nPOD : ℝ) ^ 2 * (x + Real.logb 2 (N : ℝ)) := by
    have h1 : (nPOD : ℝ) ≤ (N : ℝ) * (nPOD : ℝ) ^ 2 := by nlinarith
    have h2 : 1 ≤ x + Real.logb 2 (N : ℝ) := by linarith
    nlinarith
  have hP₁_nn : 0 ≤ invGramP1 K α β := (invGramP1_pos hβ hβα).le
  have hD₂_nn : 0 ≤ invGramD2 K α β := (invGramD2_pos K α β).le
  let T₁ := (nPOD : ℝ) ^ 2 * x * (ll + (nPOD : ℝ)) * (x + Real.logb 2 (nPOD : ℝ))
  let T₂ := (N : ℝ) * (nPOD : ℝ) ^ 2 * (x + Real.logb 2 (N : ℝ))
  have hT₁_nn : 0 ≤ T₁ := by
    have hlogn : 0 ≤ Real.logb 2 (nPOD : ℝ) := Real.logb_nonneg (by norm_num) hn_one
    dsimp [T₁]; positivity
  have hT₂_nn : 0 ≤ T₂ := by dsimp [T₂]; positivity
  have hlin1 : 2 * (invGramP1 K α β * T₁) ≤
      (2 * invGramP1 K α β + 3 * invGramD2 K α β + 2) * T₁ := by
    have hc1 : 2 * invGramP1 K α β ≤ 2 * invGramP1 K α β + 3 * invGramD2 K α β + 2 := by linarith
    calc 2 * (invGramP1 K α β * T₁) = (2 * invGramP1 K α β) * T₁ := by ring
      _ ≤ (2 * invGramP1 K α β + 3 * invGramD2 K α β + 2) * T₁ :=
          mul_le_mul_of_nonneg_right hc1 hT₁_nn
  have hlin2 : 3 * (invGramD2 K α β * T₂) + 2 * T₂ ≤
      (2 * invGramP1 K α β + 3 * invGramD2 K α β + 2) * T₂ := by
    have hc2 : 3 * invGramD2 K α β + 2 ≤ 2 * invGramP1 K α β + 3 * invGramD2 K α β + 2 := by
      linarith
    calc 3 * (invGramD2 K α β * T₂) + 2 * T₂ = (3 * invGramD2 K α β + 2) * T₂ := by ring
      _ ≤ (2 * invGramP1 K α β + 3 * invGramD2 K α β + 2) * T₂ :=
          mul_le_mul_of_nonneg_right hc2 hT₂_nn
  have hsum := add_le_add (add_le_add (add_le_add
    (mul_le_mul_of_nonneg_left (show _ ≤ invGramP1 K α β * T₁ from hinv_nnz)
      (by norm_num : (0 : ℝ) ≤ 2))
    (mul_le_mul_of_nonneg_left (show _ ≤ invGramD2 K α β * T₂ from hmul_nnz)
      (by norm_num : (0 : ℝ) ≤ 3)))
    hn_term) (le_refl (4 * (nnzCount ΦB : ℝ)))
  have hrhs_eq : (2 * invGramP1 K α β + 3 * invGramD2 K α β + 2) * T₁ +
        (2 * invGramP1 K α β + 3 * invGramD2 K α β + 2) * T₂ + 4 * (nnzCount ΦB : ℝ) =
      cInvGramParamK K α β * (nPOD : ℝ) ^ 2 * Real.logb 2 (1 / ε) *
          (Real.logb 2 (Real.logb 2 (1 / ε)) + (nPOD : ℝ)) *
          (Real.logb 2 (1 / ε) + Real.logb 2 (nPOD : ℝ)) +
        cInvGramParamK K α β * (N : ℝ) * (nPOD : ℝ) ^ 2 *
          (Real.logb 2 (1 / ε) + Real.logb 2 (N : ℝ)) + 4 * (nnzCount ΦB : ℝ) := by
    dsimp [cInvGramParamK, T₁, T₂, x, ll]; ring
  linarith [hnnz, hsum, hlin1, hlin2, hrhs_eq]

/-- Nonzero $\ell_0$ parameter bound for `invGramNet` in Proposition 3. -/
theorem nnzCount_invGramNet_prop_le {p N nPOD : ℕ} (ΦB : NeuralNetwork.ANN)
    (hinB : ΦB.inDim = p) (houtB : ΦB.outDim = N * nPOD)
    {α β ε : ℝ} (hβ : 0 < β) (hβα : β < α) (hε₀ : 0 < ε) (hε₁ : ε < 1 / 4)
    (hnPOD : 1 ≤ nPOD) (hnPOD_le : nPOD ≤ N) :
    (nnzCount (invGramNet ΦB hinB houtB α β ε) : ℝ) ≤
      cInvGramParam α β * (nPOD : ℝ) ^ 2 * Real.logb 2 (1 / ε) *
        (Real.logb 2 (Real.logb 2 (1 / ε)) + (nPOD : ℝ)) *
        (Real.logb 2 (1 / ε) + Real.logb 2 (nPOD : ℝ)) +
      cInvGramParam α β * (N : ℝ) * (nPOD : ℝ) ^ 2 *
        (Real.logb 2 (1 / ε) + Real.logb 2 (N : ℝ)) + 8 * (nnzCount ΦB : ℝ) := by
  have h := nnzCount_invGramNet_rescaled_le ΦB hinB houtB hβ hβα hε₀ hε₁ hε₀ le_rfl
    (by linarith) hnPOD hnPOD_le
  have hB_nn : (0 : ℝ) ≤ (nnzCount ΦB : ℝ) := Nat.cast_nonneg _
  dsimp [cInvGramParam]; linarith

/-- **Proposition 3 (`prop: inv BTB`)**: Suppose $B_\mu \in \mathbb{R}^{N \times n_{\mathrm{POD}}}$
satisfies $\sigma(B_\mu^T B_\mu) \subseteq [\beta^2, \alpha^2]$ ($0 < \beta < \alpha$) uniformly on
$\mathcal{D}$ and is approximable by ReLU networks $\Phi_{V,\eta}^B$ of depth $L_B(\eta)$ and
$\ell_0$ size $M_B(\eta)$. Then there exist constants $C_L^B, C_M^B > 0$ depending only on $\alpha$
and $\beta$ such that for every $\varepsilon \in (0, 1/4)$, there exists a ReLU network
$\Phi_{\mathrm{inv};\varepsilon}^{B^T B}$ of input dimension $p$ and output dimension
$n_{\mathrm{POD}}^2$ approximating $\mu \mapsto (B_\mu^T B_\mu)^{-1}$ within spectral-norm error
$\varepsilon$, with depth at most
$C_L^B \log_2(\log_2(1/\varepsilon)) (\log_2(1/\varepsilon) + \log_2 n_{\mathrm{POD}}) +
 C_L^B \log_2 N + L_B(\varepsilon_1)$
and nonzero parameter count at most
$C_M^B n_{\mathrm{POD}}^2 \log_2(1/\varepsilon) (\log_2(\log_2(1/\varepsilon)) + n_{\mathrm{POD}})
 (\log_2(1/\varepsilon) + \log_2 n_{\mathrm{POD}}) +
 C_M^B N n_{\mathrm{POD}}^2 (\log_2(1/\varepsilon) + \log_2 N) + 8 M_B(\varepsilon_1)$,
where $\varepsilon_1 = \mathrm{invGramEps1}(\varepsilon, \alpha, \beta)$. -/
theorem exists_reluNet_invGram {p N nPOD : ℕ}
    (D : Set (EuclideanSpace ℝ (Fin p))) (hD : D.Nonempty)
    (B : EuclideanSpace ℝ (Fin p) → Matrix (Fin N) (Fin nPOD) ℝ)
    {α β : ℝ} (hβ : 0 < β) (hβα : β < α) (hnPOD : 1 ≤ nPOD)
    (hSpec : ∀ μ ∈ D, spectrum ℝ ((B μ)ᵀ * B μ) ⊆ Set.Icc (β ^ 2) (α ^ 2))
    (LB MB : ℝ → ℕ)
    (hApproxB : ∀ η > 0, ∃ (ΦB : NeuralNetwork.ANN) (hinB : ΦB.inDim = p)
      (houtB : ΦB.outDim = N * nPOD), ΦB.length ≤ LB η ∧ nnzCount ΦB ≤ MB η ∧
      ∀ μ ∈ D, ‖B μ - matrVec (realizeReluAt ΦB hinB houtB μ)‖ ≤ η) :
    ∃ (CLB CMB : ℝ), 0 < CLB ∧ 0 < CMB ∧
      ∀ {ε : ℝ}, ε ∈ Set.Ioo (0 : ℝ) (1 / 4) →
        ∃ (Φ : NeuralNetwork.ANN) (hin : Φ.inDim = p) (hout : Φ.outDim = nPOD * nPOD),
          (∀ μ ∈ D, ‖((B μ)ᵀ * B μ)⁻¹ - matrVec (realizeReluAt Φ hin hout μ)‖ ≤ ε) ∧
          (Φ.length : ℝ) ≤
            CLB * Real.logb 2 (Real.logb 2 (1 / ε)) *
              (Real.logb 2 (1 / ε) + Real.logb 2 (nPOD : ℝ)) +
            CLB * Real.logb 2 (N : ℝ) + (LB (invGramEps1 ε α β) : ℝ) ∧
          (nnzCount Φ : ℝ) ≤
            CMB * (nPOD : ℝ) ^ 2 * Real.logb 2 (1 / ε) *
              (Real.logb 2 (Real.logb 2 (1 / ε)) + (nPOD : ℝ)) *
              (Real.logb 2 (1 / ε) + Real.logb 2 (nPOD : ℝ)) +
            CMB * (N : ℝ) * (nPOD : ℝ) ^ 2 * (Real.logb 2 (1 / ε) + Real.logb 2 (N : ℝ)) +
            8 * (MB (invGramEps1 ε α β) : ℝ) := by
  obtain ⟨μ₀, hμ₀⟩ := hD
  have hnPOD_le : nPOD ≤ N := le_of_spectrum_subset hβ (hSpec μ₀ hμ₀)
  have hN : 1 ≤ N := hnPOD.trans hnPOD_le
  have hα : 0 < α := hβ.trans hβα
  refine ⟨cInvGramDepth α β, cInvGramParam α β,
    cInvGramDepth_pos hβ hβα, cInvGramParam_pos hβ hβα, fun {ε} hε ↦ ?_⟩
  obtain ⟨ΦB, hinB, houtB, hLB, hMB, herrB⟩ := hApproxB (invGramEps1 ε α β)
    (invGramEps1_pos hε.1 hα hβ)
  refine ⟨invGramNet ΦB hinB houtB α β ε,
    inDim_invGramNet ΦB hinB houtB α β ε,
    outDim_invGramNet ΦB hinB houtB α β ε,
    opNorm_inv_gram_sub_invGramNet_le hβ hβα hε.1 hnPOD hN hSpec ΦB hinB houtB herrB, ?_, ?_⟩
  · have hlen := length_invGramNet_le ΦB hinB houtB hβ hβα hε.1 hε.2 hnPOD hnPOD_le
    have hLB' : (ΦB.length : ℝ) ≤ (LB (invGramEps1 ε α β) : ℝ) := by exact_mod_cast hLB
    linarith
  · have hnnz := nnzCount_invGramNet_prop_le ΦB hinB houtB hβ hβα hε.1 hε.2 hnPOD hnPOD_le
    have hMB' : (nnzCount ΦB : ℝ) ≤ (MB (invGramEps1 ε α β) : ℝ) := by exact_mod_cast hMB
    linarith

end Papers.arxiv_2404_06834

