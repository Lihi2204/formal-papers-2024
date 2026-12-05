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

public import Papers.arxiv_2404_06834.InvGramApprox

/-!
# Parametric Map Approximation Network and Error Analysis

This module formalizes Section 4.2's ReLU neural network construction and uniform Euclidean
approximation error analysis for the reduced-basis parametric map
$\mu \mapsto \mathbf{c}(\mu) = (B_\mu^T B_\mu)^{-1} B_\mu^T [\mathbf{f}(\mu); \mathbf{g}(\mu)]$
(`main theorem: approximate parametric map`, part 1) in Lean under standard Lean axioms:

1. **Tolerances & Radius Bounds**:
   * Exact tolerances `paraMapEps1`, `paraMapEps2`, `paraMapEps3`, `paraMapEps4`, `paraMapEps5`
     with closed-form identity `paraMapEps3_eq` matching Theorem 1's four-term minimum for all
     positive parameters, together with radius bounds `paraMapZ1` and `paraMapZ2`.
2. **Reduced Right-Hand Side & Full Parametric Map Networks**:
   * Intermediate ReLU subnetwork `reducedRhsProdNet` approximating
     $\mu \mapsto B_\mu^T [\mathbf{f}(\mu); \mathbf{g}(\mu)] \in \mathbb{R}^{n_{\mathrm{POD}}}$.
   * Full ReLU network `parametricMapNet` approximating $\mu \mapsto \mathbf{c}(\mu)$ uniformly on
     $\mathcal{D}$ within Euclidean error $\varepsilon$
     (`norm_parametricCoeff_sub_parametricMapNet_le`), together with structural depth and $\ell_0$
     parameter formulas (`length_parametricMapNet`, `nnzCount_parametricMapNet_raw_le`) consumed by
     `ParametricMapComplexity`.

## Main declarations

* `Papers.arxiv_2404_06834.paraMapEps1`, `Papers.arxiv_2404_06834.paraMapEps2`,
  `Papers.arxiv_2404_06834.paraMapEps3`, `Papers.arxiv_2404_06834.paraMapEps4`,
  `Papers.arxiv_2404_06834.paraMapEps5`, `Papers.arxiv_2404_06834.paraMapEps3_eq`
* `Papers.arxiv_2404_06834.paraMapZ1`, `Papers.arxiv_2404_06834.paraMapZ2`
* `Papers.arxiv_2404_06834.reducedRhsProdNet`, `Papers.arxiv_2404_06834.parametricMapNet`
* `Papers.arxiv_2404_06834.length_reducedRhsProdNet`,
  `Papers.arxiv_2404_06834.nnzCount_reducedRhsProdNet_le`,
  `Papers.arxiv_2404_06834.length_parametricMapNet`,
  `Papers.arxiv_2404_06834.nnzCount_parametricMapNet_raw_le`
* `Papers.arxiv_2404_06834.norm_parametricCoeff_sub_parametricMapNet_le`

## Source correspondence

* Section 4.2, Theorem 1 (`main theorem: approximate parametric map`, construction and part 1
  approximation error bound): `paraMapEps1`, `paraMapEps2`, `paraMapEps3`, `paraMapEps4`,
  `paraMapEps5`, `paraMapEps3_eq`, `paraMapZ1`, `paraMapZ2`, `reducedRhsProdNet`,
  `parametricMapNet`, `norm_parametricCoeff_sub_parametricMapNet_le`.

## Formalization Notes

None (in Theorem 1's statement, the third tolerance is written $\varepsilon_3$ matching the proof's
$\varepsilon_{4,1} = \mathrm{invGramEps1}(\varepsilon/(6 \alpha \gamma), \alpha, \beta)$, proved
identically equal in `paraMapEps3_eq`, while the proof uses a separate inner-multiplication
tolerance formalized as `paraMapEps3Mul`).
-/

public section

open scoped Matrix Matrix.Norms.L2Operator

namespace Papers.arxiv_2404_06834

/-! ### 1. Column-Matrix Helpers, Tolerances, and Matrix-Vector Product Subnetwork -/

private def toColMat {d : ℕ} (v : EuclideanSpace ℝ (Fin d)) : Matrix (Fin d) (Fin 1) ℝ :=
  Matrix.of fun i _ ↦ v i

private lemma vecMat_toColMat {d : ℕ} (v : EuclideanSpace ℝ (Fin d)) :
    vecMat (toColMat v) = WithLp.toLp 2 (fun i : Fin (d * 1) ↦ v (i.cast (mul_one d))) := by
  apply PiLp.ext; intro i
  have hcol : colMajorEquiv d 1 (0, i.cast (mul_one d)) = i := by
    apply Fin.ext; rw [val_colMajorEquiv]; simp
  have hv := vecMat_apply_colMajorEquiv (toColMat v) (0 : Fin 1) (i.cast (mul_one d))
  rwa [hcol] at hv

private lemma vecMat_toColMat_ofLp {d : ℕ} (v : EuclideanSpace ℝ (Fin d)) :
    (vecMat (toColMat v)).ofLp = fun i : Fin (d * 1) ↦ v.ofLp (i.cast (mul_one d)) := by
  ext i; exact congrArg (fun w : EuclideanSpace ℝ (Fin (d * 1)) ↦ w.ofLp i) (vecMat_toColMat v)

private lemma toColMat_mulVec_apply {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (v : EuclideanSpace ℝ (Fin n)) (i : Fin m) :
    (A * toColMat v) i 0 = (A *ᵥ v.ofLp) i := by
  rw [Matrix.mul_apply]; rfl

private lemma opNorm_toColMat {d : ℕ} (v : EuclideanSpace ℝ (Fin d)) :
    ‖toColMat v‖ = ‖v‖ := by
  apply le_antisymm
  · rw [Matrix.l2_opNorm_def]
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg v) fun x ↦ ?_
    have hx_eq : WithLp.toLp 2 ((toColMat v) *ᵥ x.ofLp) = x 0 • v := PiLp.ext fun i ↦ by
      change ∑ j : Fin 1, v i * x.ofLp j = x 0 * v i
      rw [Fin.sum_univ_one]; ring
    have hnorm_x0 : |x 0| = ‖x‖ := by
      have hsq : ‖x‖ ^ 2 = (x 0) ^ 2 := by
        rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_one]
      rw [← sq_abs (x 0)] at hsq
      exact (sq_eq_sq₀ (abs_nonneg _) (norm_nonneg _)).mp hsq.symm
    change ‖WithLp.toLp 2 ((toColMat v) *ᵥ x.ofLp)‖ ≤ ‖v‖ * ‖x‖
    rw [hx_eq, norm_smul, Real.norm_eq_abs, hnorm_x0, mul_comm]
  · let e : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ : Fin 1 ↦ (1 : ℝ))
    have hmv := (toColMat v).l2_opNorm_mulVec e
    have h1 : ‖e‖ = 1 := by
      have hsq : ‖e‖ ^ 2 = 1 ^ 2 := by
        rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_one]
      exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp hsq
    have hv : (toColMat v).toEuclideanLin e = v := PiLp.ext fun i ↦ by
      change ∑ j : Fin 1, v i * (1 : ℝ) = v i
      rw [Fin.sum_univ_one, mul_one]
    change ‖(toColMat v).toEuclideanLin e‖ ≤ ‖toColMat v‖ * ‖e‖ at hmv
    rwa [hv, h1, mul_one] at hmv

private lemma norm_sub_colMat {d : ℕ} (u : EuclideanSpace ℝ (Fin d))
    (w : EuclideanSpace ℝ (Fin (d * 1))) :
    ‖toColMat u - matrVec w‖ =
      ‖u - WithLp.toLp 2 (fun i : Fin d ↦ w.ofLp (i.cast (mul_one d).symm))‖ := by
  have hsub : toColMat u - matrVec w =
      toColMat (u - WithLp.toLp 2 (fun i : Fin d ↦ w.ofLp (i.cast (mul_one d).symm))) := by
    ext i j; obtain rfl := Subsingleton.elim j 0
    change u.ofLp i - w.ofLp (colMajorEquiv d 1 (0, i)) =
      u.ofLp i - w.ofLp (i.cast (mul_one d).symm)
    have hc : colMajorEquiv d 1 (0, i) = i.cast (mul_one d).symm := by
      apply Fin.ext; rw [val_colMajorEquiv]; simp
    rw [hc]
  rw [hsub, opNorm_toColMat]

/-- Tolerance $\varepsilon_1 := \min\{\frac{\varepsilon \beta^2}{12 \gamma},
\frac{\beta \sqrt{\varepsilon}}{4}, \frac{\alpha}{4}, \frac{\sqrt{\alpha \gamma}}{2}\}$ for
approximating $\mu \mapsto B_\mu$ in the reduced right-hand side product. -/
noncomputable def paraMapEps1 (ε α β γ : ℝ) : ℝ :=
  min (ε * β ^ 2 / (12 * γ))
    (min (β * Real.sqrt ε / 4) (min (α / 4) (Real.sqrt (α * γ) / 2)))

lemma paraMapEps1_def (ε α β γ : ℝ) :
    paraMapEps1 ε α β γ =
      min (ε * β ^ 2 / (12 * γ))
        (min (β * Real.sqrt ε / 4) (min (α / 4) (Real.sqrt (α * γ) / 2))) := by rfl

lemma paraMapEps1_pos {ε α β γ : ℝ} (hε : 0 < ε) (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ) :
    0 < paraMapEps1 ε α β γ := by
  rw [paraMapEps1_def]
  exact lt_min (by positivity) (lt_min (by positivity) (lt_min (by positivity) (by positivity)))

/-- Tolerance $\varepsilon_2 := \min\{\frac{\varepsilon \beta^2}{12 \alpha},
\frac{\beta \sqrt{\varepsilon}}{4}, \frac{\gamma}{4}, \frac{\sqrt{\alpha \gamma}}{2}\}$ for
approximating $\mu \mapsto [\mathbf{f}(\mu); \mathbf{g}(\mu)]$. -/
noncomputable def paraMapEps2 (ε α β γ : ℝ) : ℝ :=
  min (ε * β ^ 2 / (12 * α))
    (min (β * Real.sqrt ε / 4) (min (γ / 4) (Real.sqrt (α * γ) / 2)))

lemma paraMapEps2_def (ε α β γ : ℝ) :
    paraMapEps2 ε α β γ =
      min (ε * β ^ 2 / (12 * α))
        (min (β * Real.sqrt ε / 4) (min (γ / 4) (Real.sqrt (α * γ) / 2))) := by rfl

lemma paraMapEps2_pos {ε α β γ : ℝ} (hε : 0 < ε) (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ) :
    0 < paraMapEps2 ε α β γ := by
  rw [paraMapEps2_def]
  exact lt_min (by positivity) (lt_min (by positivity) (lt_min (by positivity) (by positivity)))

/-- Tolerance $\varepsilon_4 := \varepsilon / (6 \alpha \gamma)$ passed to `invGramNet`. -/
noncomputable def paraMapEps4 (ε α γ : ℝ) : ℝ :=
  ε / (6 * α * γ)

lemma paraMapEps4_def (ε α γ : ℝ) :
    paraMapEps4 ε α γ = ε / (6 * α * γ) := by rfl

lemma paraMapEps4_pos {ε α γ : ℝ} (hε : 0 < ε) (hα : 0 < α) (hγ : 0 < γ) :
    0 < paraMapEps4 ε α γ := by
  dsimp [paraMapEps4]; positivity

/-- Tolerance $\varepsilon_3 = \mathrm{invGramEps1}(\varepsilon / (6 \alpha \gamma), \alpha, \beta)
= \min\{\frac{\varepsilon \beta^4}{144 \alpha^2 \gamma}, \frac{\beta^2 \sqrt{6 \alpha \gamma
\varepsilon}}{24 \alpha \gamma}, \frac{\beta^2}{12 \alpha}, \frac{\beta}{3}\}$ for approximating
$\mu \mapsto B_\mu$ inside the Gram-matrix inversion subnetwork. -/
noncomputable def paraMapEps3 (ε α β γ : ℝ) : ℝ :=
  invGramEps1 (paraMapEps4 ε α γ) α β

lemma paraMapEps3_def (ε α β γ : ℝ) :
    paraMapEps3 ε α β γ = invGramEps1 (paraMapEps4 ε α γ) α β := by rfl

lemma paraMapEps3_pos {ε α β γ : ℝ} (hε : 0 < ε) (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ) :
    0 < paraMapEps3 ε α β γ :=
  invGramEps1_pos (paraMapEps4_pos hε hα hγ) hα hβ

/-- Closed-form identity showing `paraMapEps3` equals the explicit four-term minimum for all
positive $\varepsilon, \alpha, \beta, \gamma$. -/
theorem paraMapEps3_eq {ε α β γ : ℝ} (hε : 0 ≤ ε) (hα : 0 < α) (hγ : 0 < γ) :
    paraMapEps3 ε α β γ =
      min (ε * β ^ 4 / (144 * α ^ 2 * γ))
        (min (β ^ 2 * Real.sqrt (6 * α * γ * ε) / (24 * α * γ))
          (min (β ^ 2 / (12 * α)) (β / 3))) := by
  rw [paraMapEps3_def, invGramEps1_def, paraMapEps4_def]
  have hag : 0 < 6 * α * γ := by positivity
  have h1 : ε / (6 * α * γ) * β ^ 4 / (24 * α) = ε * β ^ 4 / (144 * α ^ 2 * γ) := by
    field_simp [hα.ne', hγ.ne']; ring
  have hsqrt : Real.sqrt (ε / (6 * α * γ)) = Real.sqrt (6 * α * γ * ε) / (6 * α * γ) := by
    rw [Real.sqrt_div hε]
    have h6 : 6 * α * γ * ε = (6 * α * γ) * ε := rfl
    rw [h6, Real.sqrt_mul hag.le]
    have hsq : Real.sqrt (6 * α * γ) * Real.sqrt (6 * α * γ) = 6 * α * γ :=
      Real.mul_self_sqrt hag.le
    have hs_pos : 0 < Real.sqrt (6 * α * γ) := Real.sqrt_pos.mpr hag
    rw [div_eq_div_iff hs_pos.ne' hag.ne']
    calc Real.sqrt ε * (6 * α * γ)
        = Real.sqrt ε * (Real.sqrt (6 * α * γ) * Real.sqrt (6 * α * γ)) := by rw [hsq]
      _ = Real.sqrt (6 * α * γ) * Real.sqrt ε * Real.sqrt (6 * α * γ) := by ring
  have h2 : β ^ 2 * Real.sqrt (ε / (6 * α * γ)) / 4 =
      β ^ 2 * Real.sqrt (6 * α * γ * ε) / (24 * α * γ) := by
    rw [hsqrt]; field_simp [hα.ne', hγ.ne']; ring
  rw [h1, h2]

/-- Internal multiplication tolerance for `reducedRhsProdNet`, clamped at $1/2$ so unshifted
`matMulNet` complexity bounds apply unconditionally. -/
noncomputable def paraMapEps3Mul (ε α β γ : ℝ) : ℝ :=
  min (ε * β ^ 2 / 12) (min (α * γ / 4) (1 / 2))

lemma paraMapEps3Mul_def (ε α β γ : ℝ) :
    paraMapEps3Mul ε α β γ = min (ε * β ^ 2 / 12) (min (α * γ / 4) (1 / 2)) := by rfl

lemma paraMapEps3Mul_pos {ε α β γ : ℝ} (hε : 0 < ε) (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ) :
    0 < paraMapEps3Mul ε α β γ :=
  lt_min (by positivity) (lt_min (by positivity) (by norm_num))

lemma paraMapEps3Mul_le_half (ε α β γ : ℝ) : paraMapEps3Mul ε α β γ ≤ 1 / 2 :=
  (min_le_right _ _).trans (min_le_right _ _)

/-- Final multiplication tolerance $\varepsilon_5 := \varepsilon / 3$. -/
noncomputable def paraMapEps5 (ε : ℝ) : ℝ := ε / 3

lemma paraMapEps5_def (ε : ℝ) : paraMapEps5 ε = ε / 3 := by rfl

lemma paraMapEps5_pos {ε : ℝ} (hε : 0 < ε) : 0 < paraMapEps5 ε := by
  dsimp [paraMapEps5]; positivity

lemma paraMapEps5_le_half {ε : ℝ} (hε : ε < 1 / 4) : paraMapEps5 ε ≤ 1 / 2 := by
  dsimp [paraMapEps5]; linarith

/-- Radius bound $Z_1 = \alpha + \gamma + \varepsilon_1 + \varepsilon_2$ for `reducedRhsProdNet`.
-/
noncomputable def paraMapZ1 (ε α β γ : ℝ) : ℝ :=
  α + γ + paraMapEps1 ε α β γ + paraMapEps2 ε α β γ

lemma paraMapZ1_def (ε α β γ : ℝ) :
    paraMapZ1 ε α β γ = α + γ + paraMapEps1 ε α β γ + paraMapEps2 ε α β γ := by rfl

/-- Radius bound $Z_2$ for the outer matrix-vector multiplication in `parametricMapNet`. -/
noncomputable def paraMapZ2 (ε α β γ : ℝ) : ℝ :=
  paraMapEps4 ε α γ + β ^ (-2 : ℤ) +
    α * paraMapEps2 ε α β γ + (γ + paraMapEps2 ε α β γ) * paraMapEps1 ε α β γ +
    paraMapEps3Mul ε α β γ + α * γ

lemma paraMapZ2_def (ε α β γ : ℝ) :
    paraMapZ2 ε α β γ =
      paraMapEps4 ε α γ + β ^ (-2 : ℤ) +
        α * paraMapEps2 ε α β γ + (γ + paraMapEps2 ε α β γ) * paraMapEps1 ε α β γ +
        paraMapEps3Mul ε α β γ + α * γ := by rfl

lemma paraMapZ1_pos {ε α β γ : ℝ} (hε : 0 < ε) (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ) :
    0 < paraMapZ1 ε α β γ := by
  have h1 := paraMapEps1_pos hε hα hβ hγ
  have h2 := paraMapEps2_pos hε hα hβ hγ
  dsimp [paraMapZ1]; linarith

lemma paraMapZ2_pos {ε α β γ : ℝ} (hε : 0 < ε) (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ) :
    0 < paraMapZ2 ε α β γ := by
  have h1 := paraMapEps1_pos hε hα hβ hγ
  have h2 := paraMapEps2_pos hε hα hβ hγ
  have h3 := paraMapEps3Mul_pos hε hα hβ hγ
  have h4 := paraMapEps4_pos hε hα hγ
  have hbm2 : 0 < β ^ (-2 : ℤ) := by positivity
  dsimp [paraMapZ2]
  nlinarith [mul_pos hα hγ]

private lemma rhsProd_cat_inDim {p N nPOD : ℕ} (ΦB Φfg : NeuralNetwork.ANN)
    (_hinB : ΦB.inDim = p) (houtB : ΦB.outDim = N * nPOD)
    (_hinfg : Φfg.inDim = p) (houtfg : Φfg.outDim = N) (Z₁ ε₃Mul : ℝ) :
    (matMulNet Z₁ ε₃Mul nPOD N 1).inDim =
      (parallelNet₂ (transposeApproxNet N nPOD ΦB houtB) Φfg).outDim := by
  rw [inDim_matMulNet, outDim_parallelNet₂, outDim_transposeApproxNet, houtfg, mul_one]

private lemma rhsProd_dup_inDim {p N nPOD : ℕ} (ΦB Φfg : NeuralNetwork.ANN)
    (hinB : ΦB.inDim = p) (houtB : ΦB.outDim = N * nPOD)
    (hinfg : Φfg.inDim = p) (houtfg : Φfg.outDim = N) (Z₁ ε₃Mul : ℝ) :
    (sparseConcat (matMulNet Z₁ ε₃Mul nPOD N 1)
      (parallelNet₂ (transposeApproxNet N nPOD ΦB houtB) Φfg)
      (rhsProd_cat_inDim ΦB Φfg hinB houtB hinfg houtfg Z₁ ε₃Mul)).inDim =
      (NeuralNetwork.ANN.matrixANN (dup₂Matrix p)).outDim := by
  rw [inDim_sparseConcat, NeuralNetwork.ANN.outDim_matrixANN, inDim_parallelNet₂,
    inDim_transposeApproxNet, hinB, hinfg]

/-- ReLU subnetwork $\Phi^{B^T \mathbf{fg}}$ approximating
$\mu \mapsto B_\mu^T [\mathbf{f}(\mu); \mathbf{g}(\mu)] \in \mathbb{R}^{n_{\mathrm{POD}}}$. -/
noncomputable def reducedRhsProdNet {p N nPOD : ℕ} (ΦB Φfg : NeuralNetwork.ANN)
    (hinB : ΦB.inDim = p) (houtB : ΦB.outDim = N * nPOD)
    (hinfg : Φfg.inDim = p) (houtfg : Φfg.outDim = N) (Z₁ ε₃Mul : ℝ) : NeuralNetwork.ANN :=
  (sparseConcat (matMulNet Z₁ ε₃Mul nPOD N 1)
    (parallelNet₂ (transposeApproxNet N nPOD ΦB houtB) Φfg)
    (rhsProd_cat_inDim ΦB Φfg hinB houtB hinfg houtfg Z₁ ε₃Mul)).comp
    (NeuralNetwork.ANN.matrixANN (dup₂Matrix p))
    (rhsProd_dup_inDim ΦB Φfg hinB houtB hinfg houtfg Z₁ ε₃Mul)

@[simp, grind =] lemma inDim_reducedRhsProdNet {p N nPOD : ℕ} (ΦB Φfg : NeuralNetwork.ANN)
    (hinB : ΦB.inDim = p) (houtB : ΦB.outDim = N * nPOD)
    (hinfg : Φfg.inDim = p) (houtfg : Φfg.outDim = N) (Z₁ ε₃Mul : ℝ) :
    (reducedRhsProdNet ΦB Φfg hinB houtB hinfg houtfg Z₁ ε₃Mul).inDim = p :=
  (NeuralNetwork.ANN.inDim_comp _ _ _).trans (NeuralNetwork.ANN.inDim_matrixANN _)

@[simp, grind =] lemma outDim_reducedRhsProdNet {p N nPOD : ℕ} (ΦB Φfg : NeuralNetwork.ANN)
    (hinB : ΦB.inDim = p) (houtB : ΦB.outDim = N * nPOD)
    (hinfg : Φfg.inDim = p) (houtfg : Φfg.outDim = N) (Z₁ ε₃Mul : ℝ) :
    (reducedRhsProdNet ΦB Φfg hinB houtB hinfg houtfg Z₁ ε₃Mul).outDim = nPOD := by
  dsimp only [reducedRhsProdNet]
  rw [NeuralNetwork.ANN.outDim_comp, outDim_sparseConcat, outDim_matMulNet, mul_one]

/-- Exact depth identity for `reducedRhsProdNet`. -/
lemma length_reducedRhsProdNet {p N nPOD : ℕ} (ΦB Φfg : NeuralNetwork.ANN)
    (hinB : ΦB.inDim = p) (houtB : ΦB.outDim = N * nPOD)
    (hinfg : Φfg.inDim = p) (houtfg : Φfg.outDim = N) (Z₁ ε₃Mul : ℝ) :
    (reducedRhsProdNet ΦB Φfg hinB houtB hinfg houtfg Z₁ ε₃Mul).length =
      (matMulNet Z₁ ε₃Mul nPOD N 1).length + max ΦB.length Φfg.length := by
  dsimp only [reducedRhsProdNet]
  rw [NeuralNetwork.ANN.length_comp, NeuralNetwork.ANN.length_matrixANN, length_sparseConcat,
    length_parallelNet₂, length_transposeApproxNet]
  have h1 : 1 ≤ (matMulNet Z₁ ε₃Mul nPOD N 1).length + max ΦB.length Φfg.length := by
    have := ΦB.one_le_length; omega
  omega

/-- Structural nonzero parameter bound for `reducedRhsProdNet`. -/
lemma nnzCount_reducedRhsProdNet_le {p N nPOD : ℕ} (ΦB Φfg : NeuralNetwork.ANN)
    (hinB : ΦB.inDim = p) (houtB : ΦB.outDim = N * nPOD)
    (hinfg : Φfg.inDim = p) (houtfg : Φfg.outDim = N) (Z₁ ε₃Mul : ℝ) :
    nnzCount (reducedRhsProdNet ΦB Φfg hinB houtB hinfg houtfg Z₁ ε₃Mul) ≤
      2 * nnzCount (matMulNet Z₁ ε₃Mul nPOD N 1) + 2 * nnzCount ΦB + 2 * nnzCount Φfg +
        4 * (N * nPOD + N) * max ΦB.length Φfg.length := by
  let ΦBT := transposeApproxNet N nPOD ΦB houtB
  let par := parallelNet₂ ΦBT Φfg
  let mul := matMulNet Z₁ ε₃Mul nPOD N 1
  have hdup := nnzCount_comp_rowSparse_le
    (sparseConcat mul par (rhsProd_cat_inDim ΦB Φfg hinB houtB hinfg houtfg Z₁ ε₃Mul))
    (isRowAtMostOneNonzero_dup₂Matrix p)
    (rhsProd_dup_inDim ΦB Φfg hinB houtB hinfg houtfg Z₁ ε₃Mul)
  have hcat := nnzCount_sparseConcat_parallelNet₂_le mul ΦBT Φfg
    (rhsProd_cat_inDim ΦB Φfg hinB houtB hinfg houtfg Z₁ ε₃Mul)
  rw [nnzCount_transposeApproxNet, length_transposeApproxNet, outDim_transposeApproxNet,
    houtfg, mul_comm nPOD N] at hcat
  exact hdup.trans hcat

private lemma realizeReluAt_parallelNet₂_cast {i₁ i₂ o₁ o₂ : ℕ}
    (Φ₁ Φ₂ : NeuralNetwork.ANN)
    (hin₁ : Φ₁.inDim = i₁) (hout₁ : Φ₁.outDim = o₁)
    (hin₂ : Φ₂.inDim = i₂) (hout₂ : Φ₂.outDim = o₂)
    (x₁ : EuclideanSpace ℝ (Fin i₁)) (x₂ : EuclideanSpace ℝ (Fin i₂)) :
    realizeReluAt (parallelNet₂ Φ₁ Φ₂)
      ((inDim_parallelNet₂ Φ₁ Φ₂).trans (congrArg₂ (· + ·) hin₁ hin₂))
      ((outDim_parallelNet₂ Φ₁ Φ₂).trans (congrArg₂ (· + ·) hout₁ hout₂))
      (WithLp.toLp 2 (Fin.append x₁.ofLp x₂.ofLp)) =
      WithLp.toLp 2 (Fin.append (realizeReluAt Φ₁ hin₁ hout₁ x₁).ofLp
        (realizeReluAt Φ₂ hin₂ hout₂ x₂).ofLp) := by
  rcases Φ₁ with ⟨_, _, c₁⟩
  rcases Φ₂ with ⟨_, _, c₂⟩
  change _ = i₁ at hin₁; change _ = o₁ at hout₁
  change _ = i₂ at hin₂; change _ = o₂ at hout₂
  subst hin₁; subst hout₁; subst hin₂; subst hout₂
  exact realizeReluAt_parallelNet₂ ⟨_, _, c₁⟩ ⟨_, _, c₂⟩ x₁ x₂

private lemma realizeReluAt_reducedRhsProdNet {p N nPOD : ℕ} (ΦB Φfg : NeuralNetwork.ANN)
    (hinB : ΦB.inDim = p) (houtB : ΦB.outDim = N * nPOD)
    (hinfg : Φfg.inDim = p) (houtfg : Φfg.outDim = N) (Z₁ ε₃Mul : ℝ)
    (μ : EuclideanSpace ℝ (Fin p)) :
    let ΦBT := transposeApproxNet N nPOD ΦB houtB
    let R_BT := matrVec (realizeReluAt ΦBT
      ((inDim_transposeApproxNet N nPOD ΦB houtB).trans hinB)
      (outDim_transposeApproxNet N nPOD ΦB houtB) μ)
    let R_fg := realizeReluAt Φfg hinfg houtfg μ
    realizeReluAt (reducedRhsProdNet ΦB Φfg hinB houtB hinfg houtfg Z₁ ε₃Mul)
      (inDim_reducedRhsProdNet ΦB Φfg hinB houtB hinfg houtfg Z₁ ε₃Mul)
      (outDim_reducedRhsProdNet ΦB Φfg hinB houtB hinfg houtfg Z₁ ε₃Mul) μ =
      WithLp.toLp 2 (fun i : Fin nPOD ↦
        (realizeReluAt (matMulNet Z₁ ε₃Mul nPOD N 1)
          (inDim_matMulNet Z₁ ε₃Mul nPOD N 1)
          (outDim_matMulNet Z₁ ε₃Mul nPOD N 1)
          (WithLp.toLp 2 (Fin.append (vecMat R_BT).ofLp (vecMat (toColMat R_fg)).ofLp)))
          (i.cast (mul_one nPOD).symm)) := by
  let ΦBT := transposeApproxNet N nPOD ΦB houtB
  let par := parallelNet₂ ΦBT Φfg
  let mul := matMulNet Z₁ ε₃Mul nPOD N 1
  have hcat := rhsProd_cat_inDim ΦB Φfg hinB houtB hinfg houtfg Z₁ ε₃Mul
  have hdup := rhsProd_dup_inDim ΦB Φfg hinB houtB hinfg houtfg Z₁ ε₃Mul
  have hBT_in : ΦBT.inDim = p := (inDim_transposeApproxNet N nPOD ΦB houtB).trans hinB
  have hBT_out : ΦBT.outDim = nPOD * N := outDim_transposeApproxNet N nPOD ΦB houtB
  have hfg_out1 : Φfg.outDim = N * 1 := by rw [houtfg, mul_one]
  have hpar_in : par.inDim = p + p :=
    (inDim_parallelNet₂ ΦBT Φfg).trans (congrArg₂ (· + ·) hBT_in hinfg)
  have hpar_out : par.outDim = nPOD * N + N * 1 :=
    (outDim_parallelNet₂ ΦBT Φfg).trans (congrArg₂ (· + ·) hBT_out hfg_out1)
  have hcat_in : (sparseConcat mul par hcat).inDim = p + p :=
    (inDim_sparseConcat mul par hcat).trans hpar_in
  have hcat_out : (sparseConcat mul par hcat).outDim = nPOD * 1 :=
    (outDim_sparseConcat mul par hcat).trans (outDim_matMulNet Z₁ ε₃Mul nPOD N 1)
  have hcomp := realizeReluAt_comp (sparseConcat mul par hcat)
    (NeuralNetwork.ANN.matrixANN (dup₂Matrix p)) hdup
    (NeuralNetwork.ANN.inDim_matrixANN (dup₂Matrix p))
    (NeuralNetwork.ANN.outDim_matrixANN (dup₂Matrix p))
    hcat_in hcat_out μ
  have hsc := realizeReluAt_sparseConcat mul par hcat hpar_in hpar_out
    (inDim_matMulNet Z₁ ε₃Mul nPOD N 1) (outDim_matMulNet Z₁ ε₃Mul nPOD N 1)
    (realizeReluAt (NeuralNetwork.ANN.matrixANN (dup₂Matrix p))
      (NeuralNetwork.ANN.inDim_matrixANN (dup₂Matrix p))
      (NeuralNetwork.ANN.outDim_matrixANN (dup₂Matrix p)) μ)
  have hpar_ev := realizeReluAt_parallelNet₂_cast ΦBT Φfg hBT_in hBT_out hinfg hfg_out1 μ μ
  have hdup_ev : realizeReluAt (NeuralNetwork.ANN.matrixANN (dup₂Matrix p))
      (NeuralNetwork.ANN.inDim_matrixANN (dup₂Matrix p))
      (NeuralNetwork.ANN.outDim_matrixANN (dup₂Matrix p)) μ =
      WithLp.toLp 2 (Fin.append μ.ofLp μ.ofLp) := by
    apply PiLp.ext; intro idx
    change ((NeuralNetwork.ANN.matrixANN (dup₂Matrix p)).realize NeuralNetwork.relu μ.ofLp)
      idx = _
    rw [NeuralNetwork.ANN.realize_matrixANN, mulVec_dup₂Matrix]
  have hpar_eq : realizeReluAt par hpar_in hpar_out
      (realizeReluAt (NeuralNetwork.ANN.matrixANN (dup₂Matrix p))
        (NeuralNetwork.ANN.inDim_matrixANN (dup₂Matrix p))
        (NeuralNetwork.ANN.outDim_matrixANN (dup₂Matrix p)) μ) =
      WithLp.toLp 2 (Fin.append
        (vecMat (matrVec (realizeReluAt ΦBT hBT_in hBT_out μ))).ofLp
        (vecMat (toColMat (realizeReluAt Φfg hinfg houtfg μ))).ofLp) := by
    rw [hdup_ev]
    refine hpar_ev.trans (PiLp.ext fun idx ↦ ?_)
    rw [vecMat_matrVec]
    cases idx using Fin.addCases with
    | left i₁ => simp
    | right i₂ =>
      simp only [Fin.append_right]
      rw [vecMat_toColMat_ofLp]
      rfl
  apply PiLp.ext; intro i
  have hc_i : (realizeReluAt (reducedRhsProdNet ΦB Φfg hinB houtB hinfg houtfg Z₁ ε₃Mul)
      (inDim_reducedRhsProdNet ΦB Φfg hinB houtB hinfg houtfg Z₁ ε₃Mul)
      (outDim_reducedRhsProdNet ΦB Φfg hinB houtB hinfg houtfg Z₁ ε₃Mul) μ).ofLp i =
    (realizeReluAt ((sparseConcat mul par hcat).comp (NeuralNetwork.ANN.matrixANN (dup₂Matrix p))
        hdup) (NeuralNetwork.ANN.inDim_matrixANN (dup₂Matrix p)) hcat_out μ).ofLp
      (i.cast (mul_one nPOD).symm) := rfl
  rw [hc_i, hcomp, hsc, hpar_eq]

private lemma norm_reducedRhsProdNet_sub_le {p N nPOD : ℕ}
    (B : EuclideanSpace ℝ (Fin p) → Matrix (Fin N) (Fin nPOD) ℝ)
    (fg : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin N))
    (ΦB Φfg : NeuralNetwork.ANN)
    (hinB : ΦB.inDim = p) (houtB : ΦB.outDim = N * nPOD)
    (hinfg : Φfg.inDim = p) (houtfg : Φfg.outDim = N)
    {α γ ε₁ ε₂ ε₃Mul Z₁ : ℝ} (hα : 0 < α)
    (hε₁_pos : 0 < ε₁) (hε₃_pos : 0 < ε₃Mul)
    (hZ₁_B : α + ε₁ ≤ Z₁) (hZ₁_fg : γ + ε₂ ≤ Z₁)
    (hnPOD : 1 ≤ nPOD) (hN : 1 ≤ N)
    {μ : EuclideanSpace ℝ (Fin p)}
    (hB_norm : ‖B μ‖ ≤ α) (hfg_norm : ‖fg μ‖ ≤ γ)
    (herrB : ‖B μ - matrVec (realizeReluAt ΦB hinB houtB μ)‖ ≤ ε₁)
    (herrfg : ‖fg μ - realizeReluAt Φfg hinfg houtfg μ‖ ≤ ε₂) :
    ‖WithLp.toLp 2 ((B μ)ᵀ *ᵥ (fg μ).ofLp) -
      realizeReluAt (reducedRhsProdNet ΦB Φfg hinB houtB hinfg houtfg Z₁ ε₃Mul)
        (inDim_reducedRhsProdNet ΦB Φfg hinB houtB hinfg houtfg Z₁ ε₃Mul)
        (outDim_reducedRhsProdNet ΦB Φfg hinB houtB hinfg houtfg Z₁ ε₃Mul) μ‖ ≤
      α * ε₂ + (γ + ε₂) * ε₁ + ε₃Mul := by
  let ΦBT := transposeApproxNet N nPOD ΦB houtB
  let R_BT := matrVec (realizeReluAt ΦBT
    ((inDim_transposeApproxNet N nPOD ΦB houtB).trans hinB)
    (outDim_transposeApproxNet N nPOD ΦB houtB) μ)
  let R_fg := realizeReluAt Φfg hinfg houtfg μ
  let R_mul := realizeReluAt (matMulNet Z₁ ε₃Mul nPOD N 1)
    (inDim_matMulNet Z₁ ε₃Mul nPOD N 1) (outDim_matMulNet Z₁ ε₃Mul nPOD N 1)
    (WithLp.toLp 2 (Fin.append (vecMat R_BT).ofLp (vecMat (toColMat R_fg)).ofLp))
  have hR_BT_err : ‖(B μ)ᵀ - R_BT‖ ≤ ε₁ := by
    rw [opNorm_transpose_sub_transposeApproxNet ΦB hinB houtB]
    exact herrB
  have hR_BT_norm : ‖R_BT‖ ≤ α + ε₁ := by
    have hBT_norm : ‖(B μ)ᵀ‖ ≤ α := by rw [opNorm_transpose]; exact hB_norm
    calc ‖R_BT‖ = ‖(B μ)ᵀ + (R_BT - (B μ)ᵀ)‖ := by abel_nf
      _ ≤ ‖(B μ)ᵀ‖ + ‖R_BT - (B μ)ᵀ‖ := norm_add_le _ _
      _ = ‖(B μ)ᵀ‖ + ‖(B μ)ᵀ - R_BT‖ := by rw [norm_sub_rev]
      _ ≤ α + ε₁ := add_le_add hBT_norm hR_BT_err
  have hR_fg_norm : ‖toColMat R_fg‖ ≤ γ + ε₂ := by
    rw [opNorm_toColMat]
    calc ‖R_fg‖ = ‖fg μ + (R_fg - fg μ)‖ := by abel_nf
      _ ≤ ‖fg μ‖ + ‖R_fg - fg μ‖ := norm_add_le _ _
      _ = ‖fg μ‖ + ‖fg μ - R_fg‖ := by rw [norm_sub_rev]
      _ ≤ γ + ε₂ := add_le_add hfg_norm herrfg
  have hZ₁_pos : 0 < Z₁ := lt_of_lt_of_le (add_pos hα hε₁_pos) hZ₁_B
  have hMul_err : ‖R_BT * toColMat R_fg - matrVec R_mul‖ ≤ ε₃Mul :=
    norm_matMul_sub_matMulNet_le hnPOD hN (le_refl 1) hZ₁_pos hε₃_pos R_BT (toColMat R_fg)
      (hR_BT_norm.trans hZ₁_B) (hR_fg_norm.trans hZ₁_fg)
  have hTermIV : ‖(B μ)ᵀ * toColMat (fg μ) - (B μ)ᵀ * toColMat R_fg‖ ≤ α * ε₂ := by
    rw [← Matrix.mul_sub]
    have hsub_col : toColMat (fg μ) - toColMat R_fg = toColMat (fg μ - R_fg) := by
      ext i j; rfl
    calc ‖(B μ)ᵀ * (toColMat (fg μ) - toColMat R_fg)‖
        ≤ ‖(B μ)ᵀ‖ * ‖toColMat (fg μ) - toColMat R_fg‖ := Matrix.l2_opNorm_mul _ _
      _ = ‖B μ‖ * ‖fg μ - R_fg‖ := by rw [opNorm_transpose, hsub_col, opNorm_toColMat]
      _ ≤ α * ε₂ := mul_le_mul hB_norm herrfg (norm_nonneg _) hα.le
  have hTermV : ‖(B μ)ᵀ * toColMat R_fg - R_BT * toColMat R_fg‖ ≤ (γ + ε₂) * ε₁ := by
    rw [← Matrix.sub_mul]
    calc ‖((B μ)ᵀ - R_BT) * toColMat R_fg‖
        ≤ ‖(B μ)ᵀ - R_BT‖ * ‖toColMat R_fg‖ := Matrix.l2_opNorm_mul _ _
      _ ≤ ε₁ * (γ + ε₂) := mul_le_mul hR_BT_err hR_fg_norm (norm_nonneg _) hε₁_pos.le
      _ = (γ + ε₂) * ε₁ := mul_comm _ _
  have hMat_eq : ‖(B μ)ᵀ * toColMat (fg μ) - matrVec R_mul‖ =
      ‖WithLp.toLp 2 ((B μ)ᵀ *ᵥ (fg μ).ofLp) -
        realizeReluAt (reducedRhsProdNet ΦB Φfg hinB houtB hinfg houtfg Z₁ ε₃Mul)
          (inDim_reducedRhsProdNet ΦB Φfg hinB houtB hinfg houtfg Z₁ ε₃Mul)
          (outDim_reducedRhsProdNet ΦB Φfg hinB houtB hinfg houtfg Z₁ ε₃Mul) μ‖ := by
    have hprod : (B μ)ᵀ * toColMat (fg μ) = toColMat (WithLp.toLp 2 ((B μ)ᵀ *ᵥ (fg μ).ofLp)) := by
      ext i j; obtain rfl := Subsingleton.elim j 0; exact toColMat_mulVec_apply (B μ)ᵀ (fg μ) i
    rw [hprod, realizeReluAt_reducedRhsProdNet, norm_sub_colMat]
  rw [← hMat_eq]
  have htri : (B μ)ᵀ * toColMat (fg μ) - matrVec R_mul =
      ((B μ)ᵀ * toColMat (fg μ) - (B μ)ᵀ * toColMat R_fg) +
      ((B μ)ᵀ * toColMat R_fg - R_BT * toColMat R_fg) +
      (R_BT * toColMat R_fg - matrVec R_mul) := by abel
  rw [htri]
  exact ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)).trans
    (by linarith [hTermIV, hTermV, hMul_err])

/-! ### 2. Full Parametric Map Network (Theorem 1) -/

private lemma paraMap_cat_inDim {p N nPOD : ℕ} (ΦB_inv ΦB_rhs Φfg : NeuralNetwork.ANN)
    (hinB_inv : ΦB_inv.inDim = p) (houtB_inv : ΦB_inv.outDim = N * nPOD)
    (hinB_rhs : ΦB_rhs.inDim = p) (houtB_rhs : ΦB_rhs.outDim = N * nPOD)
    (hinfg : Φfg.inDim = p) (houtfg : Φfg.outDim = N) (α β γ ε : ℝ) :
    (matMulNet (paraMapZ2 ε α β γ) (paraMapEps5 ε) nPOD nPOD 1).inDim =
      (parallelNet₂
        (invGramNet ΦB_inv hinB_inv houtB_inv α β (paraMapEps4 ε α γ))
        (reducedRhsProdNet ΦB_rhs Φfg hinB_rhs houtB_rhs hinfg houtfg
          (paraMapZ1 ε α β γ) (paraMapEps3Mul ε α β γ))).outDim := by
  rw [inDim_matMulNet, outDim_parallelNet₂, outDim_invGramNet, outDim_reducedRhsProdNet, mul_one]

private lemma paraMap_dup_inDim {p N nPOD : ℕ} (ΦB_inv ΦB_rhs Φfg : NeuralNetwork.ANN)
    (hinB_inv : ΦB_inv.inDim = p) (houtB_inv : ΦB_inv.outDim = N * nPOD)
    (hinB_rhs : ΦB_rhs.inDim = p) (houtB_rhs : ΦB_rhs.outDim = N * nPOD)
    (hinfg : Φfg.inDim = p) (houtfg : Φfg.outDim = N) (α β γ ε : ℝ) :
    (sparseConcat (matMulNet (paraMapZ2 ε α β γ) (paraMapEps5 ε) nPOD nPOD 1)
      (parallelNet₂
        (invGramNet ΦB_inv hinB_inv houtB_inv α β (paraMapEps4 ε α γ))
        (reducedRhsProdNet ΦB_rhs Φfg hinB_rhs houtB_rhs hinfg houtfg
          (paraMapZ1 ε α β γ) (paraMapEps3Mul ε α β γ)))
      (paraMap_cat_inDim ΦB_inv ΦB_rhs Φfg hinB_inv houtB_inv hinB_rhs houtB_rhs hinfg houtfg
        α β γ ε)).inDim =
      (NeuralNetwork.ANN.matrixANN (dup₂Matrix p)).outDim := by
  rw [inDim_sparseConcat, NeuralNetwork.ANN.outDim_matrixANN, inDim_parallelNet₂,
    inDim_invGramNet, inDim_reducedRhsProdNet]

/-- Explicit ReLU neural network $\Phi_{\mathrm{para}; \varepsilon}^{\mathbf{c}}$ approximating
$\mu \mapsto \mathbf{c}(\mu) = (B_\mu^T B_\mu)^{-1} B_\mu^T [\mathbf{f}(\mu); \mathbf{g}(\mu)]$
on $\mathcal{D}$ using $\Phi_{V, \varepsilon_3}^B$ (for `invGramNet`) and
$\Phi_{V, \varepsilon_1}^B$, $\Phi_{\varepsilon_2}^{\mathbf{fg}}$ (for `reducedRhsProdNet`). -/
noncomputable def parametricMapNet {p N nPOD : ℕ} (ΦB_inv ΦB_rhs Φfg : NeuralNetwork.ANN)
    (hinB_inv : ΦB_inv.inDim = p) (houtB_inv : ΦB_inv.outDim = N * nPOD)
    (hinB_rhs : ΦB_rhs.inDim = p) (houtB_rhs : ΦB_rhs.outDim = N * nPOD)
    (hinfg : Φfg.inDim = p) (houtfg : Φfg.outDim = N) (α β γ ε : ℝ) : NeuralNetwork.ANN :=
  (sparseConcat (matMulNet (paraMapZ2 ε α β γ) (paraMapEps5 ε) nPOD nPOD 1)
    (parallelNet₂
      (invGramNet ΦB_inv hinB_inv houtB_inv α β (paraMapEps4 ε α γ))
      (reducedRhsProdNet ΦB_rhs Φfg hinB_rhs houtB_rhs hinfg houtfg
        (paraMapZ1 ε α β γ) (paraMapEps3Mul ε α β γ)))
    (paraMap_cat_inDim ΦB_inv ΦB_rhs Φfg hinB_inv houtB_inv hinB_rhs houtB_rhs hinfg houtfg
      α β γ ε)).comp
    (NeuralNetwork.ANN.matrixANN (dup₂Matrix p))
    (paraMap_dup_inDim ΦB_inv ΦB_rhs Φfg hinB_inv houtB_inv hinB_rhs houtB_rhs hinfg houtfg
      α β γ ε)

@[simp, grind =] lemma inDim_parametricMapNet {p N nPOD : ℕ}
    (ΦB_inv ΦB_rhs Φfg : NeuralNetwork.ANN)
    (hinB_inv : ΦB_inv.inDim = p) (houtB_inv : ΦB_inv.outDim = N * nPOD)
    (hinB_rhs : ΦB_rhs.inDim = p) (houtB_rhs : ΦB_rhs.outDim = N * nPOD)
    (hinfg : Φfg.inDim = p) (houtfg : Φfg.outDim = N) (α β γ ε : ℝ) :
    (parametricMapNet ΦB_inv ΦB_rhs Φfg hinB_inv houtB_inv hinB_rhs houtB_rhs hinfg houtfg
      α β γ ε).inDim = p :=
  (NeuralNetwork.ANN.inDim_comp _ _ _).trans (NeuralNetwork.ANN.inDim_matrixANN _)

@[simp, grind =] lemma outDim_parametricMapNet {p N nPOD : ℕ}
    (ΦB_inv ΦB_rhs Φfg : NeuralNetwork.ANN)
    (hinB_inv : ΦB_inv.inDim = p) (houtB_inv : ΦB_inv.outDim = N * nPOD)
    (hinB_rhs : ΦB_rhs.inDim = p) (houtB_rhs : ΦB_rhs.outDim = N * nPOD)
    (hinfg : Φfg.inDim = p) (houtfg : Φfg.outDim = N) (α β γ ε : ℝ) :
    (parametricMapNet ΦB_inv ΦB_rhs Φfg hinB_inv houtB_inv hinB_rhs houtB_rhs hinfg houtfg
      α β γ ε).outDim = nPOD := by
  dsimp only [parametricMapNet]
  rw [NeuralNetwork.ANN.outDim_comp, outDim_sparseConcat, outDim_matMulNet, mul_one]

/-- Exact depth identity for `parametricMapNet`. -/
lemma length_parametricMapNet {p N nPOD : ℕ} (ΦB_inv ΦB_rhs Φfg : NeuralNetwork.ANN)
    (hinB_inv : ΦB_inv.inDim = p) (houtB_inv : ΦB_inv.outDim = N * nPOD)
    (hinB_rhs : ΦB_rhs.inDim = p) (houtB_rhs : ΦB_rhs.outDim = N * nPOD)
    (hinfg : Φfg.inDim = p) (houtfg : Φfg.outDim = N) (α β γ ε : ℝ) :
    (parametricMapNet ΦB_inv ΦB_rhs Φfg hinB_inv houtB_inv hinB_rhs houtB_rhs hinfg houtfg
      α β γ ε).length =
      (matMulNet (paraMapZ2 ε α β γ) (paraMapEps5 ε) nPOD nPOD 1).length +
        max (invGramNet ΦB_inv hinB_inv houtB_inv α β (paraMapEps4 ε α γ)).length
          (reducedRhsProdNet ΦB_rhs Φfg hinB_rhs houtB_rhs hinfg houtfg
            (paraMapZ1 ε α β γ) (paraMapEps3Mul ε α β γ)).length := by
  dsimp only [parametricMapNet]
  rw [NeuralNetwork.ANN.length_comp, NeuralNetwork.ANN.length_matrixANN, length_sparseConcat,
    length_parallelNet₂]
  have h1 : 1 ≤ (matMulNet (paraMapZ2 ε α β γ) (paraMapEps5 ε) nPOD nPOD 1).length +
      max (invGramNet ΦB_inv hinB_inv houtB_inv α β (paraMapEps4 ε α γ)).length
        (reducedRhsProdNet ΦB_rhs Φfg hinB_rhs houtB_rhs hinfg houtfg
          (paraMapZ1 ε α β γ) (paraMapEps3Mul ε α β γ)).length := by
    have := (invGramNet ΦB_inv hinB_inv houtB_inv α β (paraMapEps4 ε α γ)).one_le_length
    omega
  omega

/-- Structural nonzero parameter bound for `parametricMapNet`. -/
lemma nnzCount_parametricMapNet_raw_le {p N nPOD : ℕ}
    (ΦB_inv ΦB_rhs Φfg : NeuralNetwork.ANN)
    (hinB_inv : ΦB_inv.inDim = p) (houtB_inv : ΦB_inv.outDim = N * nPOD)
    (hinB_rhs : ΦB_rhs.inDim = p) (houtB_rhs : ΦB_rhs.outDim = N * nPOD)
    (hinfg : Φfg.inDim = p) (houtfg : Φfg.outDim = N) (α β γ ε : ℝ) :
    let invN := invGramNet ΦB_inv hinB_inv houtB_inv α β (paraMapEps4 ε α γ)
    let rhsN := reducedRhsProdNet ΦB_rhs Φfg hinB_rhs houtB_rhs hinfg houtfg
      (paraMapZ1 ε α β γ) (paraMapEps3Mul ε α β γ)
    let mulN := matMulNet (paraMapZ2 ε α β γ) (paraMapEps5 ε) nPOD nPOD 1
    nnzCount (parametricMapNet ΦB_inv ΦB_rhs Φfg hinB_inv houtB_inv hinB_rhs houtB_rhs hinfg houtfg
        α β γ ε) ≤
      2 * nnzCount mulN + 2 * nnzCount invN + 2 * nnzCount rhsN +
        4 * (nPOD * nPOD + nPOD) * max invN.length rhsN.length := by
  let invN := invGramNet ΦB_inv hinB_inv houtB_inv α β (paraMapEps4 ε α γ)
  let rhsN := reducedRhsProdNet ΦB_rhs Φfg hinB_rhs houtB_rhs hinfg houtfg
    (paraMapZ1 ε α β γ) (paraMapEps3Mul ε α β γ)
  let mulN := matMulNet (paraMapZ2 ε α β γ) (paraMapEps5 ε) nPOD nPOD 1
  have hdup := nnzCount_comp_rowSparse_le
    (sparseConcat mulN (parallelNet₂ invN rhsN)
      (paraMap_cat_inDim ΦB_inv ΦB_rhs Φfg hinB_inv houtB_inv hinB_rhs houtB_rhs hinfg houtfg
        α β γ ε))
    (isRowAtMostOneNonzero_dup₂Matrix p)
    (paraMap_dup_inDim ΦB_inv ΦB_rhs Φfg hinB_inv houtB_inv hinB_rhs houtB_rhs hinfg houtfg
      α β γ ε)
  have hcat := nnzCount_sparseConcat_parallelNet₂_le mulN invN rhsN
    (paraMap_cat_inDim ΦB_inv ΦB_rhs Φfg hinB_inv houtB_inv hinB_rhs houtB_rhs hinfg houtfg
      α β γ ε)
  have hout_inv : invN.outDim = nPOD * nPOD := outDim_invGramNet _ _ _ _ _ _
  have hout_rhs : rhsN.outDim = nPOD := outDim_reducedRhsProdNet _ _ _ _ _ _ _ _
  rw [hout_inv, hout_rhs] at hcat
  exact hdup.trans hcat

private lemma realizeReluAt_parametricMapNet {p N nPOD : ℕ}
    (ΦB_inv ΦB_rhs Φfg : NeuralNetwork.ANN)
    (hinB_inv : ΦB_inv.inDim = p) (houtB_inv : ΦB_inv.outDim = N * nPOD)
    (hinB_rhs : ΦB_rhs.inDim = p) (houtB_rhs : ΦB_rhs.outDim = N * nPOD)
    (hinfg : Φfg.inDim = p) (houtfg : Φfg.outDim = N) (α β γ ε : ℝ)
    (μ : EuclideanSpace ℝ (Fin p)) :
    let invN := invGramNet ΦB_inv hinB_inv houtB_inv α β (paraMapEps4 ε α γ)
    let rhsN := reducedRhsProdNet ΦB_rhs Φfg hinB_rhs houtB_rhs hinfg houtfg
      (paraMapZ1 ε α β γ) (paraMapEps3Mul ε α β γ)
    let mulN := matMulNet (paraMapZ2 ε α β γ) (paraMapEps5 ε) nPOD nPOD 1
    let R_inv := matrVec (realizeReluAt invN (inDim_invGramNet _ _ _ _ _ _)
      (outDim_invGramNet _ _ _ _ _ _) μ)
    let R_rhs := realizeReluAt rhsN (inDim_reducedRhsProdNet _ _ _ _ _ _ _ _)
      (outDim_reducedRhsProdNet _ _ _ _ _ _ _ _) μ
    realizeReluAt (parametricMapNet ΦB_inv ΦB_rhs Φfg hinB_inv houtB_inv hinB_rhs houtB_rhs
        hinfg houtfg α β γ ε)
      (inDim_parametricMapNet ΦB_inv ΦB_rhs Φfg hinB_inv houtB_inv hinB_rhs houtB_rhs hinfg houtfg
        α β γ ε)
      (outDim_parametricMapNet ΦB_inv ΦB_rhs Φfg hinB_inv houtB_inv hinB_rhs houtB_rhs hinfg houtfg
        α β γ ε) μ =
      WithLp.toLp 2 (fun i : Fin nPOD ↦
        (realizeReluAt mulN (inDim_matMulNet _ _ _ _ _) (outDim_matMulNet _ _ _ _ _)
          (WithLp.toLp 2 (Fin.append (vecMat R_inv).ofLp (vecMat (toColMat R_rhs)).ofLp)))
          (i.cast (mul_one nPOD).symm)) := by
  let invN := invGramNet ΦB_inv hinB_inv houtB_inv α β (paraMapEps4 ε α γ)
  let rhsN := reducedRhsProdNet ΦB_rhs Φfg hinB_rhs houtB_rhs hinfg houtfg
    (paraMapZ1 ε α β γ) (paraMapEps3Mul ε α β γ)
  let mulN := matMulNet (paraMapZ2 ε α β γ) (paraMapEps5 ε) nPOD nPOD 1
  have hcat := paraMap_cat_inDim ΦB_inv ΦB_rhs Φfg hinB_inv houtB_inv hinB_rhs houtB_rhs
    hinfg houtfg α β γ ε
  have hdup := paraMap_dup_inDim ΦB_inv ΦB_rhs Φfg hinB_inv houtB_inv hinB_rhs houtB_rhs
    hinfg houtfg α β γ ε
  let par := parallelNet₂ invN rhsN
  have hinv_in : invN.inDim = p := inDim_invGramNet _ _ _ _ _ _
  have hinv_out : invN.outDim = nPOD * nPOD := outDim_invGramNet _ _ _ _ _ _
  have hrhs_in : rhsN.inDim = p := inDim_reducedRhsProdNet _ _ _ _ _ _ _ _
  have hrhs_out1 : rhsN.outDim = nPOD * 1 := by rw [outDim_reducedRhsProdNet, mul_one]
  have hpar_in : par.inDim = p + p :=
    (inDim_parallelNet₂ invN rhsN).trans (congrArg₂ (· + ·) hinv_in hrhs_in)
  have hpar_out : par.outDim = nPOD * nPOD + nPOD * 1 :=
    (outDim_parallelNet₂ invN rhsN).trans (congrArg₂ (· + ·) hinv_out hrhs_out1)
  have hcat_in : (sparseConcat mulN par hcat).inDim = p + p :=
    (inDim_sparseConcat mulN par hcat).trans hpar_in
  have hcat_out : (sparseConcat mulN par hcat).outDim = nPOD * 1 :=
    (outDim_sparseConcat mulN par hcat).trans (outDim_matMulNet _ _ _ _ _)
  have hcomp := realizeReluAt_comp (sparseConcat mulN par hcat)
    (NeuralNetwork.ANN.matrixANN (dup₂Matrix p)) hdup
    (NeuralNetwork.ANN.inDim_matrixANN (dup₂Matrix p))
    (NeuralNetwork.ANN.outDim_matrixANN (dup₂Matrix p))
    hcat_in hcat_out μ
  have hsc := realizeReluAt_sparseConcat mulN par hcat hpar_in hpar_out
    (inDim_matMulNet _ _ _ _ _) (outDim_matMulNet _ _ _ _ _)
    (realizeReluAt (NeuralNetwork.ANN.matrixANN (dup₂Matrix p))
      (NeuralNetwork.ANN.inDim_matrixANN (dup₂Matrix p))
      (NeuralNetwork.ANN.outDim_matrixANN (dup₂Matrix p)) μ)
  have hpar_ev := realizeReluAt_parallelNet₂_cast invN rhsN hinv_in hinv_out hrhs_in hrhs_out1 μ μ
  have hdup_ev : realizeReluAt (NeuralNetwork.ANN.matrixANN (dup₂Matrix p))
      (NeuralNetwork.ANN.inDim_matrixANN (dup₂Matrix p))
      (NeuralNetwork.ANN.outDim_matrixANN (dup₂Matrix p)) μ =
      WithLp.toLp 2 (Fin.append μ.ofLp μ.ofLp) := by
    apply PiLp.ext; intro idx
    change ((NeuralNetwork.ANN.matrixANN (dup₂Matrix p)).realize NeuralNetwork.relu μ.ofLp)
      idx = _
    rw [NeuralNetwork.ANN.realize_matrixANN, mulVec_dup₂Matrix]
  have hpar_eq : realizeReluAt par hpar_in hpar_out
      (realizeReluAt (NeuralNetwork.ANN.matrixANN (dup₂Matrix p))
        (NeuralNetwork.ANN.inDim_matrixANN (dup₂Matrix p))
        (NeuralNetwork.ANN.outDim_matrixANN (dup₂Matrix p)) μ) =
      WithLp.toLp 2 (Fin.append
        (vecMat (matrVec (realizeReluAt invN hinv_in hinv_out μ))).ofLp
        (vecMat (toColMat (realizeReluAt rhsN hrhs_in
          (outDim_reducedRhsProdNet _ _ _ _ _ _ _ _) μ))).ofLp) := by
    rw [hdup_ev]
    refine hpar_ev.trans (PiLp.ext fun idx ↦ ?_)
    rw [vecMat_matrVec]
    cases idx using Fin.addCases with
    | left i₁ => simp
    | right i₂ =>
      simp only [Fin.append_right]
      rw [vecMat_toColMat_ofLp]
      rfl
  apply PiLp.ext; intro i
  have hc_i : (realizeReluAt (parametricMapNet ΦB_inv ΦB_rhs Φfg hinB_inv houtB_inv
        hinB_rhs houtB_rhs hinfg houtfg α β γ ε)
      (inDim_parametricMapNet ΦB_inv ΦB_rhs Φfg hinB_inv houtB_inv hinB_rhs houtB_rhs hinfg houtfg
        α β γ ε)
      (outDim_parametricMapNet ΦB_inv ΦB_rhs Φfg hinB_inv houtB_inv hinB_rhs houtB_rhs hinfg houtfg
        α β γ ε) μ).ofLp i =
    (realizeReluAt ((sparseConcat mulN par hcat).comp (NeuralNetwork.ANN.matrixANN (dup₂Matrix p))
        hdup) (NeuralNetwork.ANN.inDim_matrixANN (dup₂Matrix p)) hcat_out μ).ofLp
      (i.cast (mul_one nPOD).symm) := rfl
  rw [hc_i, hcomp, hsc, hpar_eq]

/-- **Euclidean approximation error for `parametricMapNet`** (Theorem 1, error estimate):
for any $\varepsilon > 0$, under uniform Gram spectrum containment
$\sigma(B_\mu^T B_\mu) \subseteq [\beta^2, \alpha^2]$ and RHS norm bound $\|[\mathbf{f}(\mu);
\mathbf{g}(\mu)]\|_2 \le \gamma$ on $\mathcal{D}$, if $\Phi_{B,\mathrm{inv}}$,
$\Phi_{B,\mathrm{rhs}}$, and $\Phi_{\mathbf{fg}}$ achieve errors `paraMapEps3`, `paraMapEps1`,
and `paraMapEps2` respectively, then `parametricMapNet` approximates `parametricCoeff (B μ) (fg μ)`
within Euclidean error $\varepsilon$ uniformly on $\mathcal{D}$. -/
theorem norm_parametricCoeff_sub_parametricMapNet_le {p N nPOD : ℕ}
    {D : Set (EuclideanSpace ℝ (Fin p))}
    {B : EuclideanSpace ℝ (Fin p) → Matrix (Fin N) (Fin nPOD) ℝ}
    {fg : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin N)}
    {α β γ ε : ℝ} (hβ : 0 < β) (hβα : β < α) (hγ : 0 < γ) (hε₀ : 0 < ε)
    (hnPOD : 1 ≤ nPOD) (hN : 1 ≤ N)
    (hSpec : ∀ μ ∈ D, spectrum ℝ ((B μ)ᵀ * B μ) ⊆ Set.Icc (β ^ 2) (α ^ 2))
    (hfg_bd : ∀ μ ∈ D, ‖fg μ‖ ≤ γ)
    (ΦB_inv ΦB_rhs Φfg : NeuralNetwork.ANN)
    (hinB_inv : ΦB_inv.inDim = p) (houtB_inv : ΦB_inv.outDim = N * nPOD)
    (hinB_rhs : ΦB_rhs.inDim = p) (houtB_rhs : ΦB_rhs.outDim = N * nPOD)
    (hinfg : Φfg.inDim = p) (houtfg : Φfg.outDim = N)
    (herrB_inv : ∀ μ ∈ D, ‖B μ - matrVec (realizeReluAt ΦB_inv hinB_inv houtB_inv μ)‖ ≤
      paraMapEps3 ε α β γ)
    (herrB_rhs : ∀ μ ∈ D, ‖B μ - matrVec (realizeReluAt ΦB_rhs hinB_rhs houtB_rhs μ)‖ ≤
      paraMapEps1 ε α β γ)
    (herrfg : ∀ μ ∈ D, ‖fg μ - realizeReluAt Φfg hinfg houtfg μ‖ ≤ paraMapEps2 ε α β γ) :
    ∀ μ ∈ D, ‖parametricCoeff (B μ) (fg μ) -
      realizeReluAt (parametricMapNet ΦB_inv ΦB_rhs Φfg hinB_inv houtB_inv hinB_rhs houtB_rhs
          hinfg houtfg α β γ ε)
        (inDim_parametricMapNet ΦB_inv ΦB_rhs Φfg hinB_inv houtB_inv hinB_rhs houtB_rhs
          hinfg houtfg α β γ ε)
        (outDim_parametricMapNet ΦB_inv ΦB_rhs Φfg hinB_inv houtB_inv hinB_rhs houtB_rhs
          hinfg houtfg α β γ ε) μ‖ ≤ ε := by
  intro μ hμ
  have hα : 0 < α := hβ.trans hβα
  let ε₁ := paraMapEps1 ε α β γ
  let ε₂ := paraMapEps2 ε α β γ
  let ε₃M := paraMapEps3Mul ε α β γ
  let ε₄ := paraMapEps4 ε α γ
  let ε₅ := paraMapEps5 ε
  let Z₁ := paraMapZ1 ε α β γ
  let Z₂ := paraMapZ2 ε α β γ
  have hε₁_pos : 0 < ε₁ := paraMapEps1_pos hε₀ hα hβ hγ
  have hε₂_pos : 0 < ε₂ := paraMapEps2_pos hε₀ hα hβ hγ
  have hε₃M_pos : 0 < ε₃M := paraMapEps3Mul_pos hε₀ hα hβ hγ
  have hε₄_pos : 0 < ε₄ := paraMapEps4_pos hε₀ hα hγ
  have hε₅_pos : 0 < ε₅ := paraMapEps5_pos hε₀
  have hZ₁_B : α + ε₁ ≤ Z₁ := by dsimp [Z₁, paraMapZ1, ε₁]; linarith
  have hZ₁_fg : γ + ε₂ ≤ Z₁ := by dsimp [Z₁, paraMapZ1, ε₂]; linarith
  have hZ₂_pos : 0 < Z₂ := paraMapZ2_pos hε₀ hα hβ hγ
  have hB_norm : ‖B μ‖ ≤ α := opNorm_le_of_gram_spectrum_subset hα.le (hSpec μ hμ)
  have hInv_norm : ‖((B μ)ᵀ * B μ)⁻¹‖ ≤ β ^ (-2 : ℤ) := by
    have h0 := opNorm_inv_gram_le_of_spectrum_subset hβ (hSpec μ hμ)
    rwa [show (β ^ 2)⁻¹ = β ^ (-2 : ℤ) by norm_num] at h0
  have hInv_err : ‖((B μ)ᵀ * B μ)⁻¹ - matrVec (realizeReluAt
      (invGramNet ΦB_inv hinB_inv houtB_inv α β ε₄)
      (inDim_invGramNet _ _ _ _ _ _) (outDim_invGramNet _ _ _ _ _ _) μ)‖ ≤ ε₄ :=
    opNorm_inv_gram_sub_invGramNet_le hβ hβα hε₄_pos hnPOD hN hSpec ΦB_inv hinB_inv houtB_inv
      (fun ν hν ↦ (herrB_inv ν hν).trans_eq (paraMapEps3_def ε α β γ)) μ hμ
  have hRhs_err : ‖WithLp.toLp 2 ((B μ)ᵀ *ᵥ (fg μ).ofLp) -
      realizeReluAt (reducedRhsProdNet ΦB_rhs Φfg hinB_rhs houtB_rhs hinfg houtfg Z₁ ε₃M)
        (inDim_reducedRhsProdNet _ _ _ _ _ _ _ _)
        (outDim_reducedRhsProdNet _ _ _ _ _ _ _ _) μ‖ ≤ α * ε₂ + (γ + ε₂) * ε₁ + ε₃M :=
    norm_reducedRhsProdNet_sub_le B fg ΦB_rhs Φfg hinB_rhs houtB_rhs hinfg houtfg hα
      hε₁_pos hε₃M_pos hZ₁_B hZ₁_fg hnPOD hN hB_norm (hfg_bd μ hμ)
      (herrB_rhs μ hμ) (herrfg μ hμ)
  let R_inv := matrVec (realizeReluAt (invGramNet ΦB_inv hinB_inv houtB_inv α β ε₄)
    (inDim_invGramNet _ _ _ _ _ _) (outDim_invGramNet _ _ _ _ _ _) μ)
  let R_rhs := realizeReluAt (reducedRhsProdNet ΦB_rhs Φfg hinB_rhs houtB_rhs hinfg houtfg Z₁ ε₃M)
    (inDim_reducedRhsProdNet _ _ _ _ _ _ _ _) (outDim_reducedRhsProdNet _ _ _ _ _ _ _ _) μ
  let R_mul := realizeReluAt (matMulNet Z₂ ε₅ nPOD nPOD 1)
    (inDim_matMulNet _ _ _ _ _) (outDim_matMulNet _ _ _ _ _)
    (WithLp.toLp 2 (Fin.append (vecMat R_inv).ofLp (vecMat (toColMat R_rhs)).ofLp))
  have hR_inv_norm : ‖R_inv‖ ≤ Z₂ := by
    have h1 : ‖R_inv‖ ≤ ε₄ + β ^ (-2 : ℤ) := by
      calc ‖R_inv‖ = ‖((B μ)ᵀ * B μ)⁻¹ + (R_inv - ((B μ)ᵀ * B μ)⁻¹)‖ := by abel_nf
        _ ≤ ‖((B μ)ᵀ * B μ)⁻¹‖ + ‖R_inv - ((B μ)ᵀ * B μ)⁻¹‖ := norm_add_le _ _
        _ = ‖((B μ)ᵀ * B μ)⁻¹‖ + ‖((B μ)ᵀ * B μ)⁻¹ - R_inv‖ := by rw [norm_sub_rev]
        _ ≤ β ^ (-2 : ℤ) + ε₄ := add_le_add hInv_norm hInv_err
        _ = ε₄ + β ^ (-2 : ℤ) := add_comm _ _
    have h2 : ε₄ + β ^ (-2 : ℤ) ≤ Z₂ := by
      dsimp [Z₂, paraMapZ2, ε₁, ε₂, ε₃M, ε₄]
      nlinarith [mul_pos hα hγ]
    exact h1.trans h2
  have hR_rhs_bound : ‖R_rhs‖ ≤ α * ε₂ + (γ + ε₂) * ε₁ + ε₃M + α * γ := by
    have hexact_norm : ‖WithLp.toLp 2 ((B μ)ᵀ *ᵥ (fg μ).ofLp)‖ ≤ α * γ := by
      have hcol_eq : toColMat (WithLp.toLp 2 ((B μ)ᵀ *ᵥ (fg μ).ofLp)) =
          (B μ)ᵀ * toColMat (fg μ) := by
        ext i j; obtain rfl := Subsingleton.elim j 0
        exact (toColMat_mulVec_apply (B μ)ᵀ (fg μ) i).symm
      rw [← opNorm_toColMat, hcol_eq]
      calc ‖(B μ)ᵀ * toColMat (fg μ)‖
          ≤ ‖(B μ)ᵀ‖ * ‖toColMat (fg μ)‖ := Matrix.l2_opNorm_mul _ _
        _ = ‖B μ‖ * ‖fg μ‖ := by rw [opNorm_transpose, opNorm_toColMat]
        _ ≤ α * γ := mul_le_mul hB_norm (hfg_bd μ hμ) (norm_nonneg _) hα.le
    calc ‖R_rhs‖ = ‖WithLp.toLp 2 ((B μ)ᵀ *ᵥ (fg μ).ofLp) +
          (R_rhs - WithLp.toLp 2 ((B μ)ᵀ *ᵥ (fg μ).ofLp))‖ := by abel_nf
      _ ≤ ‖WithLp.toLp 2 ((B μ)ᵀ *ᵥ (fg μ).ofLp)‖ +
            ‖R_rhs - WithLp.toLp 2 ((B μ)ᵀ *ᵥ (fg μ).ofLp)‖ := norm_add_le _ _
      _ = ‖WithLp.toLp 2 ((B μ)ᵀ *ᵥ (fg μ).ofLp)‖ +
            ‖WithLp.toLp 2 ((B μ)ᵀ *ᵥ (fg μ).ofLp) - R_rhs‖ := by rw [norm_sub_rev]
      _ ≤ α * γ + (α * ε₂ + (γ + ε₂) * ε₁ + ε₃M) := add_le_add hexact_norm hRhs_err
      _ = α * ε₂ + (γ + ε₂) * ε₁ + ε₃M + α * γ := by ring
  have hR_rhs_Z₂ : ‖toColMat R_rhs‖ ≤ Z₂ := by
    rw [opNorm_toColMat]
    have h2 : α * ε₂ + (γ + ε₂) * ε₁ + ε₃M + α * γ ≤ Z₂ := by
      dsimp [Z₂, paraMapZ2, ε₁, ε₂, ε₃M, ε₄]
      linarith [hε₄_pos, show (0 : ℝ) ≤ β ^ (-2 : ℤ) by positivity]
    exact hR_rhs_bound.trans h2
  have hMul_err : ‖R_inv * toColMat R_rhs - matrVec R_mul‖ ≤ ε₅ :=
    norm_matMul_sub_matMulNet_le hnPOD hnPOD (le_refl 1) hZ₂_pos hε₅_pos R_inv
      (toColMat R_rhs) hR_inv_norm hR_rhs_Z₂
  have hε₁_1 : ε₁ ≤ ε * β ^ 2 / (12 * γ) := min_le_left _ _
  have hε₁_2 : ε₁ ≤ β * Real.sqrt ε / 4 := (min_le_right _ _).trans (min_le_left _ _)
  have hε₁_3 : ε₁ ≤ α / 4 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hε₁_4 : ε₁ ≤ Real.sqrt (α * γ) / 2 :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have hε₂_1 : ε₂ ≤ ε * β ^ 2 / (12 * α) := min_le_left _ _
  have hε₂_2 : ε₂ ≤ β * Real.sqrt ε / 4 := (min_le_right _ _).trans (min_le_left _ _)
  have hε₂_3 : ε₂ ≤ γ / 4 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hε₂_4 : ε₂ ≤ Real.sqrt (α * γ) / 2 :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have hε₃M_1 : ε₃M ≤ ε * β ^ 2 / 12 := min_le_left _ _
  have hε₃M_2 : ε₃M ≤ α * γ / 4 := (min_le_right _ _).trans (min_le_left _ _)
  have hε₄_1 : ε₄ = ε / (6 * α * γ) := rfl
  have haε₂ : α * ε₂ ≤ ε * β ^ 2 / 12 := by
    calc α * ε₂ ≤ α * (ε * β ^ 2 / (12 * α)) := mul_le_mul_of_nonneg_left hε₂_1 hα.le
      _ = ε * β ^ 2 / 12 := by field_simp [hα.ne']
  have hγε₁ : γ * ε₁ ≤ ε * β ^ 2 / 12 := by
    calc γ * ε₁ ≤ γ * (ε * β ^ 2 / (12 * γ)) := mul_le_mul_of_nonneg_left hε₁_1 hγ.le
      _ = ε * β ^ 2 / 12 := by field_simp [hγ.ne']
  have hε₁₂ : ε₂ * ε₁ ≤ ε * β ^ 2 / 16 := by
    have hprod : ε₂ * ε₁ ≤ (β * Real.sqrt ε / 4) * (β * Real.sqrt ε / 4) :=
      mul_le_mul hε₂_2 hε₁_2 hε₁_pos.le (by positivity)
    have hsq : (β * Real.sqrt ε / 4) * (β * Real.sqrt ε / 4) = ε * β ^ 2 / 16 := by
      rw [show (β * Real.sqrt ε / 4) * (β * Real.sqrt ε / 4) =
        (Real.sqrt ε) ^ 2 * β ^ 2 / 16 by ring, Real.sq_sqrt hε₀.le]
    exact hprod.trans_eq hsq
  have hsum_inner : α * ε₂ + (γ + ε₂) * ε₁ + ε₃M ≤ ε * β ^ 2 / 3 := by
    linarith [show (γ + ε₂) * ε₁ = γ * ε₁ + ε₂ * ε₁ by ring]
  have hTermI_est : β ^ (-2 : ℤ) * (α * ε₂ + (γ + ε₂) * ε₁ + ε₃M) ≤ ε / 3 := by
    have hbm2 : 0 ≤ β ^ (-2 : ℤ) := by positivity
    calc β ^ (-2 : ℤ) * (α * ε₂ + (γ + ε₂) * ε₁ + ε₃M)
        ≤ β ^ (-2 : ℤ) * (ε * β ^ 2 / 3) := mul_le_mul_of_nonneg_left hsum_inner hbm2
      _ = (β ^ 2)⁻¹ * (ε * β ^ 2 / 3) := by norm_num
      _ = ε / 3 := by field_simp [hβ.ne']
  have hTermI : ‖((B μ)ᵀ * B μ)⁻¹ * toColMat (WithLp.toLp 2 ((B μ)ᵀ *ᵥ (fg μ).ofLp)) -
      ((B μ)ᵀ * B μ)⁻¹ * toColMat R_rhs‖ ≤ ε / 3 := by
    rw [← Matrix.mul_sub]
    have hsub_col : toColMat (WithLp.toLp 2 ((B μ)ᵀ *ᵥ (fg μ).ofLp)) - toColMat R_rhs =
        toColMat (WithLp.toLp 2 ((B μ)ᵀ *ᵥ (fg μ).ofLp) - R_rhs) := by
      ext i j; rfl
    calc ‖((B μ)ᵀ * B μ)⁻¹ * (toColMat (WithLp.toLp 2 ((B μ)ᵀ *ᵥ (fg μ).ofLp)) -
          toColMat R_rhs)‖
        ≤ ‖((B μ)ᵀ * B μ)⁻¹‖ *
            ‖toColMat (WithLp.toLp 2 ((B μ)ᵀ *ᵥ (fg μ).ofLp)) - toColMat R_rhs‖ :=
          Matrix.l2_opNorm_mul _ _
      _ = ‖((B μ)ᵀ * B μ)⁻¹‖ * ‖WithLp.toLp 2 ((B μ)ᵀ *ᵥ (fg μ).ofLp) - R_rhs‖ := by
          rw [hsub_col, opNorm_toColMat]
      _ ≤ β ^ (-2 : ℤ) * (α * ε₂ + (γ + ε₂) * ε₁ + ε₃M) :=
          mul_le_mul hInv_norm hRhs_err (norm_nonneg _) (by positivity)
      _ ≤ ε / 3 := hTermI_est
  have hinner_bd2 : α * ε₂ + (γ + ε₂) * ε₁ + ε₃M ≤ α * γ := by
    have h1 : α * ε₂ ≤ α * (γ / 4) := mul_le_mul_of_nonneg_left hε₂_3 hα.le
    have h2 : γ * ε₁ ≤ γ * (α / 4) := mul_le_mul_of_nonneg_left hε₁_3 hγ.le
    have h3 : ε₂ * ε₁ ≤ α * γ / 4 := by
      have hprod : ε₂ * ε₁ ≤ (Real.sqrt (α * γ) / 2) * (Real.sqrt (α * γ) / 2) :=
        mul_le_mul hε₂_4 hε₁_4 hε₁_pos.le (by positivity)
      have hsq : (Real.sqrt (α * γ) / 2) * (Real.sqrt (α * γ) / 2) = α * γ / 4 := by
        rw [show (Real.sqrt (α * γ) / 2) * (Real.sqrt (α * γ) / 2) =
          (Real.sqrt (α * γ)) ^ 2 / 4 by ring, Real.sq_sqrt (mul_pos hα hγ).le]
      exact hprod.trans_eq hsq
    linarith [show (γ + ε₂) * ε₁ = γ * ε₁ + ε₂ * ε₁ by ring]
  have hTermII : ‖((B μ)ᵀ * B μ)⁻¹ * toColMat R_rhs - R_inv * toColMat R_rhs‖ ≤ ε / 3 := by
    rw [← Matrix.sub_mul]
    have hR_rhs_2ag : ‖toColMat R_rhs‖ ≤ 2 * (α * γ) := by
      rw [opNorm_toColMat]; linarith
    calc ‖(((B μ)ᵀ * B μ)⁻¹ - R_inv) * toColMat R_rhs‖
        ≤ ‖((B μ)ᵀ * B μ)⁻¹ - R_inv‖ * ‖toColMat R_rhs‖ := Matrix.l2_opNorm_mul _ _
      _ ≤ ε₄ * (2 * (α * γ)) := mul_le_mul hInv_err hR_rhs_2ag (norm_nonneg _) hε₄_pos.le
      _ = (ε / (6 * α * γ)) * (2 * (α * γ)) := by rw [hε₄_1]
      _ = ε / 3 := by field_simp [hα.ne', hγ.ne']; ring
  have hMat_eq : ‖((B μ)ᵀ * B μ)⁻¹ * toColMat (WithLp.toLp 2 ((B μ)ᵀ *ᵥ (fg μ).ofLp)) -
        matrVec R_mul‖ =
      ‖parametricCoeff (B μ) (fg μ) -
        realizeReluAt (parametricMapNet ΦB_inv ΦB_rhs Φfg hinB_inv houtB_inv hinB_rhs houtB_rhs
            hinfg houtfg α β γ ε)
          (inDim_parametricMapNet ΦB_inv ΦB_rhs Φfg hinB_inv houtB_inv hinB_rhs houtB_rhs
            hinfg houtfg α β γ ε)
          (outDim_parametricMapNet ΦB_inv ΦB_rhs Φfg hinB_inv houtB_inv hinB_rhs houtB_rhs
            hinfg houtfg α β γ ε) μ‖ := by
    have hcoeff : ((B μ)ᵀ * B μ)⁻¹ * toColMat (WithLp.toLp 2 ((B μ)ᵀ *ᵥ (fg μ).ofLp)) =
        toColMat (parametricCoeff (B μ) (fg μ)) := by
      ext i j; obtain rfl := Subsingleton.elim j 0
      rw [toColMat_mulVec_apply, parametricCoeff_def, moorePenroseFullColRank_def]
      change (((B μ)ᵀ * B μ)⁻¹ *ᵥ ((B μ)ᵀ *ᵥ (fg μ).ofLp)) i =
        ((((B μ)ᵀ * B μ)⁻¹ * (B μ)ᵀ) *ᵥ (fg μ).ofLp) i
      rw [Matrix.mulVec_mulVec]
    rw [hcoeff, realizeReluAt_parametricMapNet, norm_sub_colMat]
  rw [← hMat_eq]
  have htri : ((B μ)ᵀ * B μ)⁻¹ * toColMat (WithLp.toLp 2 ((B μ)ᵀ *ᵥ (fg μ).ofLp)) - matrVec R_mul =
      (((B μ)ᵀ * B μ)⁻¹ * toColMat (WithLp.toLp 2 ((B μ)ᵀ *ᵥ (fg μ).ofLp)) -
        ((B μ)ᵀ * B μ)⁻¹ * toColMat R_rhs) +
      (((B μ)ᵀ * B μ)⁻¹ * toColMat R_rhs - R_inv * toColMat R_rhs) +
      (R_inv * toColMat R_rhs - matrVec R_mul) := by abel
  rw [htri]
  exact ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)).trans
    (by linarith [hTermI, hTermII, hMul_err, show ε₅ = ε / 3 from rfl])


end Papers.arxiv_2404_06834
