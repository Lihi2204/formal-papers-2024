module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thomas A. Courtade, Max Fathi, "Stability
   of the Poincaré–Korn Inequality", arXiv:2405.01441, https://arxiv.org/abs/2405.01441, DOI:
   https://doi.org/10.1007/s00205-025-02127-7. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2405_01441.ApproxStein
public import Papers.arxiv_2405_01441.CenteredSteinTest
public import Papers.arxiv_2405_01441.GaussianPoincareKorn
public import Papers.arxiv_2405_01441.LogConcaveRigidity
public import Papers.arxiv_2405_01441.Zolotarev

import Mathlib.Analysis.InnerProductSpace.Trace
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Quantitative Zolotarev Stability and Rigidity of the Poincaré--Korn Inequality

Second-order matrix Stein kernel $V(x) = \|x\|^{-2} x \varphi_g(x)^T$ and its smooth radial
approximations $V_\delta(x) = (\|x\|^2 + \delta^2)^{-1} x \varphi_g(x)^T$, quantitative Zolotarev
stability of the Poincaré--Korn constant (Theorem 1), Gaussian rigidity under equality (Corollary 1,
answering Question 1), and the resolution of Conjecture 1 for Thomas A. Courtade and Max Fathi,
*Stability of the Poincaré--Korn inequality* (`arXiv:2405.01441v1`,
`main.tex`), proved under standard Lean axioms.

## Main declarations

- Second-order Stein matrix and smooth radial regularization (`main.tex` lines 536--574):
  `Papers.arxiv_2405_01441.stabilityConst`,
  `Papers.arxiv_2405_01441.stabilityConst_lt_twenty`,
  `Papers.arxiv_2405_01441.steinKernelMatrix`,
  `Papers.arxiv_2405_01441.steinKernelMatrix_mul_coord`,
  `Papers.arxiv_2405_01441.continuous_steinKernelMatrix`,
  `Papers.arxiv_2405_01441.differentiableAt_steinKernelMatrix_entry`,
  `Papers.arxiv_2405_01441.l2Norm_gradient_steinKernelMatrix_le`,
  `Papers.arxiv_2405_01441.steinKernelMatrixReg`.
- Main quantitative stability theorem (`\label{thm:MainResult}`, `main.tex` lines 163--169,
  565--575):
  `Papers.arxiv_2405_01441.zolotarevDist2_stdGaussian_le_of_ne_top`,
  `Papers.arxiv_2405_01441.zolotarevDist2_stdGaussian_le`,
  `Papers.arxiv_2405_01441.zolotarevDist2_stdGaussian_le_twenty`,
  `Papers.arxiv_2405_01441.poincareKorn_stability`.
- Rigidity corollary and Question 1 / Conjecture 1 (`main.tex` lines 118--120, 144--146, 172--174):
  `Papers.arxiv_2405_01441.eq_stdGaussian_of_poincareKornConstant_eq`,
  `Papers.arxiv_2405_01441.poincareKornConstant_eq_stdGaussian_iff`,
  `Papers.arxiv_2405_01441.conjecture_cdhmm`.

## Source correspondence

- Section 1 (`main.tex` lines 118--120, 144--146, 163--174): Conjecture 1, Question 1, Theorem 1,
  and Corollary 1.
- Section 2.4 (`main.tex` lines 536--575): second-order Stein matrix $V$, smooth approximations,
  entrywise $L^2(\mu)$ gradient bound $\le 5/2$, and proof of Theorem 1.

## Formalization Notes

See `Papers/arxiv_2405_01441/CenteredSteinTest.lean` and `README.md#formalization-notes` for
the centered-test-function and Barbour-solution regularity repairs (`main.tex` lines 506, 527, 531);
in addition, in `main.tex` line 556 the third quotient term $|x_i| \, |\nabla [\varphi_g(x)]_j| /
|x|^2$ is bounded by $|x_i| / |x| \le 1$, yielding the pointwise bound $|\nabla([V(x)]_{ij})| \le
5 / 2$ directly without invoking $|x_i|$.
-/

public section

noncomputable section

namespace Papers.arxiv_2405_01441

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ContDiff ENNReal Gradient InnerProductSpace NNReal RealInnerProductSpace

/-! ### 1. Universal Stability Constant and Second-Order Stein Matrix -/

section SteinKernelMatrix

/-- Sharp universal prefactor $\frac{5}{2}\left(1 + \frac{10}{\sqrt{3}}\right) < 20$ in Theorem 1
(`main.tex` lines 166, 570--571). -/
def stabilityConst : ℝ := (5 / 2 : ℝ) * approxSteinConst

/-- Definitional unfolding of `stabilityConst`. -/
theorem stabilityConst_def : stabilityConst = (5 / 2 : ℝ) * approxSteinConst := by rfl

/-- Positivity of `stabilityConst`. -/
theorem stabilityConst_pos : 0 < stabilityConst := by
  rw [stabilityConst_def, approxSteinConst_def]
  positivity

/-- Numerical upper bound `stabilityConst < 20` (`main.tex` line 571). -/
theorem stabilityConst_lt_twenty : stabilityConst < 20 := by
  rw [stabilityConst_def]
  linarith [approxSteinConst_lt_seven]

/-- Singular second-order Stein matrix $V(x) = \|x\|^{-2} x \varphi_g(x)^T$ for $x \neq 0$ and $0$
at $x = 0$ (`main.tex` lines 538--541). -/
def steinKernelMatrix {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : Matrix (Fin n) (Fin n) ℝ :=
  if x = 0 then 0
  else Matrix.of fun i j ↦ (x i * barbourCenteredSol f x j) / ‖x‖ ^ 2

/-- Definitional unfolding of `steinKernelMatrix`. -/
theorem steinKernelMatrix_def {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    steinKernelMatrix f x =
      if x = 0 then 0
      else Matrix.of fun i j ↦ (x i * barbourCenteredSol f x j) / ‖x‖ ^ 2 := by
  rfl

@[simp]
theorem steinKernelMatrix_zero {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ) :
    steinKernelMatrix f 0 = 0 := by
  simp [steinKernelMatrix_def]

/-- Smooth radial regularization $V_\delta(x) = (\|x\|^2 + \delta^2)^{-1} x \varphi_g(x)^T$ of the
second-order Stein matrix (`main.tex` line 574). -/
def steinKernelMatrixReg {n : ℕ} (δ : ℝ) (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦ (x i * barbourCenteredSol f x j) / (‖x‖ ^ 2 + δ ^ 2)

/-- Definitional unfolding of `steinKernelMatrixReg`. -/
theorem steinKernelMatrixReg_def {n : ℕ} (δ : ℝ) (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    steinKernelMatrixReg δ f x =
      Matrix.of fun i j ↦ (x i * barbourCenteredSol f x j) / (‖x‖ ^ 2 + δ ^ 2) := by
  rfl

@[simp]
theorem steinKernelMatrixReg_apply {n : ℕ} (δ : ℝ) (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (i j : Fin n) :
    steinKernelMatrixReg δ f x i j = (x i * barbourCenteredSol f x j) / (‖x‖ ^ 2 + δ ^ 2) := by
  rfl

/-- Exact algebraic identity $V(x)^T x = \varphi_g(x)$ for all $x \in \mathbb{R}^n$
(`main.tex` line 545). -/
theorem steinKernelMatrix_mul_coord {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (j : Fin n) :
    ∑ i : Fin n, steinKernelMatrix f x i j * x i = barbourCenteredSol f x j := by
  by_cases hx : x = 0
  · subst hx; simp
  · have hnorm_ne : ‖x‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hx)
    simp only [steinKernelMatrix_def, hx, ↓reduceIte, Matrix.of_apply]
    calc ∑ i : Fin n, (x i * barbourCenteredSol f x j) / ‖x‖ ^ 2 * x i
        = (∑ i : Fin n, x i ^ 2) * (barbourCenteredSol f x j / ‖x‖ ^ 2) := by
            rw [Finset.sum_mul]
            exact Finset.sum_congr rfl fun i _ ↦ by ring
      _ = ‖x‖ ^ 2 * (barbourCenteredSol f x j / ‖x‖ ^ 2) := by
            rw [EuclideanSpace.real_norm_sq_eq x]
      _ = barbourCenteredSol f x j := mul_div_cancel₀ _ hnorm_ne

private lemma barbourCenteredSol_coord_eq_inner {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (y : EuclideanSpace ℝ (Fin n)) (j : Fin n) :
    barbourCenteredSol f y j = ⟪barbourCenteredSol f y, EuclideanSpace.single j (1 : ℝ)⟫_ℝ := by
  rw [EuclideanSpace.inner_single_right]; simp

private lemma abs_barbourCenteredSol_coord_le_half_sq {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : ContDiff ℝ 2 f)
    (hH : ∀ y, TauCeti.PDE.eucHsSq (fderiv ℝ (gradient f) y) ≤ 1)
    (x : EuclideanSpace ℝ (Fin n)) (j : Fin n) :
    |barbourCenteredSol f x j| ≤ (1 / 2 : ℝ) * ‖x‖ ^ 2 :=
  (PiLp.norm_apply_le (barbourCenteredSol f x) j).trans
    (norm_barbourCenteredSol_le_half_sq hf hH x)

/-- Continuity of `steinKernelMatrix f` on all of `EuclideanSpace ℝ (Fin n)`, including at the
origin (`main.tex` lines 547--548). -/
theorem continuous_steinKernelMatrix {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : ContDiff ℝ 2 f)
    (hH : ∀ y, TauCeti.PDE.eucHsSq (fderiv ℝ (gradient f) y) ≤ 1) :
    Continuous (steinKernelMatrix f) := by
  have hφ_cont : Continuous (barbourCenteredSol f) :=
    (barbourCenteredSol_stein_pde hf ⟨1, hH⟩).1.continuous
  refine continuous_matrix fun i j ↦ continuous_iff_continuousAt.mpr fun x₀ ↦ ?_
  by_cases hx₀ : x₀ = 0
  · subst hx₀
    rw [Metric.continuousAt_iff]
    intro ε hε
    refine ⟨2 * ε, by positivity, fun x hx ↦ ?_⟩
    have hx_lt : ‖x‖ < 2 * ε := by simpa [dist_zero_right] using hx
    have hbd : |steinKernelMatrix f x i j| ≤ (1 / 2 : ℝ) * ‖x‖ := by
      by_cases h0 : x = 0
      · subst h0; simp
      · simp only [steinKernelMatrix_def, h0, ↓reduceIte, Matrix.of_apply]
        have hpos : 0 < ‖x‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr h0)
        rw [abs_div, abs_mul, abs_of_pos hpos, div_le_iff₀ hpos]
        have hi : |x i| ≤ ‖x‖ := PiLp.norm_apply_le x i
        have hj := abs_barbourCenteredSol_coord_le_half_sq hf hH x j
        calc |x i| * |barbourCenteredSol f x j|
            ≤ ‖x‖ * ((1 / 2 : ℝ) * ‖x‖ ^ 2) :=
              mul_le_mul hi hj (abs_nonneg _) (norm_nonneg x)
          _ = (1 / 2 : ℝ) * ‖x‖ * ‖x‖ ^ 2 := by ring
    simpa [steinKernelMatrix_zero, Real.dist_eq] using hbd.trans_lt (by linarith)
  · have hnorm_ne : ‖x₀‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hx₀)
    have hcont_q : ContinuousAt
        (fun x : EuclideanSpace ℝ (Fin n) ↦ (x i * barbourCenteredSol f x j) / ‖x‖ ^ 2) x₀ :=
      (((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.continuousAt.mul
        ((EuclideanSpace.proj (𝕜 := ℝ) j).continuous.comp hφ_cont).continuousAt).div
        (continuous_norm.pow 2).continuousAt hnorm_ne)
    refine hcont_q.congr ?_
    filter_upwards [isOpen_ne.mem_nhds hx₀] with x hx
    simp [steinKernelMatrix_def, hx]

private lemma hasGradientAt_quotient_coord {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : ContDiff ℝ 2 f)
    (hH : ∀ y, TauCeti.PDE.eucHsSq (fderiv ℝ (gradient f) y) ≤ 1)
    {c : ℝ} {x : EuclideanSpace ℝ (Fin n)} (hs : ‖x‖ ^ 2 + c ≠ 0) (i j : Fin n) :
    let ψ : EuclideanSpace ℝ (Fin n) → ℝ := fun y ↦ barbourCenteredSol f y j
    let s : ℝ := ‖x‖ ^ 2 + c
    HasGradientAt (fun y : EuclideanSpace ℝ (Fin n) ↦ (y i * ψ y) / (‖y‖ ^ 2 + c))
      (-((2 * x i * ψ x / s ^ 2) • x) +
        (ψ x / s) • EuclideanSpace.single i (1 : ℝ) +
        (x i / s) • gradient ψ x) x := by
  intro ψ s
  have hφ_diff : Differentiable ℝ (barbourCenteredSol f) :=
    (barbourCenteredSol_stein_pde hf ⟨1, hH⟩).1.differentiable (by decide)
  have hψ_diff : DifferentiableAt ℝ ψ x :=
    ((EuclideanSpace.proj (𝕜 := ℝ) j).differentiableAt.comp x (hφ_diff x))
  have hxi_fd : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) ↦ y i)
      (EuclideanSpace.proj (𝕜 := ℝ) i) x :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt
  have hψ_fd : HasFDerivAt ψ (InnerProductSpace.toDual ℝ _ (gradient ψ x)) x :=
    hasGradientAt_iff_hasFDerivAt.mp hψ_diff.hasGradientAt
  have hden_fd : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) ↦ ‖y‖ ^ 2 + c)
      ((2 : ℝ) • innerSL ℝ x) x := by
    simpa [two_smul] using ((hasStrictFDerivAt_norm_sq x).hasFDerivAt.add_const c)
  have hinv_fd : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) ↦ (‖y‖ ^ 2 + c)⁻¹)
      (-(s ^ 2)⁻¹ • ((2 : ℝ) • innerSL ℝ x)) x := by
    change HasFDerivAt (Inv.inv ∘ fun y ↦ ‖y‖ ^ 2 + c) _ x
    exact HasDerivAt.comp_hasFDerivAt x (hasDerivAt_inv hs) hden_fd
  rw [hasGradientAt_iff_hasFDerivAt]
  simp_rw [div_eq_mul_inv]
  refine (((hxi_fd.mul hψ_fd).mul hinv_fd).congr_fderiv ?_)
  ext w
  simp only [add_apply, smul_apply, neg_apply, Pi.mul_apply, PiLp.proj_apply,
    InnerProductSpace.toDual_apply_apply, innerSL_apply_apply, map_add, map_neg, map_smul,
    smul_eq_mul, EuclideanSpace.inner_single_left, RCLike.conj_to_real, one_mul]
  dsimp only [s] at hs ⊢
  field_simp [hs]
  ring

private lemma norm_quotient_grad_vec_le {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : ContDiff ℝ 2 f)
    (hH : ∀ y, TauCeti.PDE.eucHsSq (fderiv ℝ (gradient f) y) ≤ 1)
    {c : ℝ} (hc : 0 ≤ c) {x : EuclideanSpace ℝ (Fin n)} (hs : 0 < ‖x‖ ^ 2 + c)
    (i j : Fin n) :
    let ψ : EuclideanSpace ℝ (Fin n) → ℝ := fun y ↦ barbourCenteredSol f y j
    let s : ℝ := ‖x‖ ^ 2 + c
    ‖-((2 * x i * ψ x / s ^ 2) • x) +
      (ψ x / s) • EuclideanSpace.single i (1 : ℝ) +
      (x i / s) • gradient ψ x‖ ≤ 5 / 2 := by
  intro ψ s
  have hxi : |x i| ≤ ‖x‖ := PiLp.norm_apply_le x i
  have hψ_sq : |ψ x| ≤ (1 / 2 : ℝ) * ‖x‖ ^ 2 :=
    abs_barbourCenteredSol_coord_le_half_sq hf hH x j
  have hψ_eq : ψ = fun y ↦ ⟪barbourCenteredSol f y, EuclideanSpace.single j (1 : ℝ)⟫_ℝ :=
    funext fun y ↦ barbourCenteredSol_coord_eq_inner f y j
  have hgψ : ‖gradient ψ x‖ ≤ ‖x‖ := by
    rw [hψ_eq]
    exact norm_gradient_barbourCenteredSol_coord_le hf hH x (by simp)
  have hnx_le_s : ‖x‖ ^ 2 ≤ s := by dsimp [s]; linarith
  have ht1 : ‖-((2 * x i * ψ x / s ^ 2) • x)‖ ≤ 1 := by
    rw [norm_neg, norm_smul, Real.norm_eq_abs, abs_div, abs_mul, abs_mul,
      abs_of_pos (two_pos : (0 : ℝ) < 2), abs_of_pos (sq_pos_of_pos hs),
      div_mul_eq_mul_div, div_le_one (sq_pos_of_pos hs)]
    calc 2 * |x i| * |ψ x| * ‖x‖
        ≤ 2 * ‖x‖ * ((1 / 2 : ℝ) * ‖x‖ ^ 2) * ‖x‖ := by
          gcongr
      _ = (‖x‖ ^ 2) ^ 2 := by ring
      _ ≤ s ^ 2 := pow_le_pow_left₀ (sq_nonneg _) hnx_le_s 2
  have ht2 : ‖(ψ x / s) • EuclideanSpace.single i (1 : ℝ)‖ ≤ 1 / 2 := by
    rw [norm_smul, Real.norm_eq_abs, abs_div, abs_of_pos hs,
      show ‖EuclideanSpace.single i (1 : ℝ)‖ = 1 by simp, mul_one, div_le_iff₀ hs]
    exact hψ_sq.trans (mul_le_mul_of_nonneg_left hnx_le_s (by positivity))
  have ht3 : ‖(x i / s) • gradient ψ x‖ ≤ 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_div, abs_of_pos hs, div_mul_eq_mul_div,
      div_le_one hs]
    calc |x i| * ‖gradient ψ x‖ ≤ ‖x‖ * ‖x‖ := mul_le_mul hxi hgψ (norm_nonneg _) (norm_nonneg _)
      _ = ‖x‖ ^ 2 := (sq ‖x‖).symm
      _ ≤ s := hnx_le_s
  calc ‖-((2 * x i * ψ x / s ^ 2) • x) +
        (ψ x / s) • EuclideanSpace.single i (1 : ℝ) +
        (x i / s) • gradient ψ x‖
      ≤ ‖-((2 * x i * ψ x / s ^ 2) • x) + (ψ x / s) • EuclideanSpace.single i (1 : ℝ)‖ +
          ‖(x i / s) • gradient ψ x‖ := norm_add_le _ _
    _ ≤ (‖-((2 * x i * ψ x / s ^ 2) • x)‖ +
          ‖(ψ x / s) • EuclideanSpace.single i (1 : ℝ)‖) +
          ‖(x i / s) • gradient ψ x‖ := add_le_add (norm_add_le _ _) le_rfl
    _ ≤ (1 + 1 / 2) + 1 := by linarith
    _ = 5 / 2 := by norm_num

/-- Differentiability of `[steinKernelMatrix f ·]_{ij}` on `ℝ^n \ {0}` (`main.tex` line 550). -/
theorem differentiableAt_steinKernelMatrix_entry {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : ContDiff ℝ 2 f)
    (hH : ∀ y, TauCeti.PDE.eucHsSq (fderiv ℝ (gradient f) y) ≤ 1)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ≠ 0) (i j : Fin n) :
    DifferentiableAt ℝ (fun y ↦ steinKernelMatrix f y i j) x := by
  have hs : ‖x‖ ^ 2 + 0 ≠ 0 := by
    simpa using (sq_pos_of_pos (norm_pos_iff.mpr hx)).ne'
  have hgrad := hasGradientAt_quotient_coord hf hH hs i j
  refine hgrad.differentiableAt.congr_of_eventuallyEq ?_
  filter_upwards [isOpen_ne.mem_nhds hx] with y hy
  simp [steinKernelMatrix_def, hy]

/-- Pointwise gradient bound `‖gradient (fun y ↦ steinKernelMatrix f y i j) x‖ ≤ 5 / 2` across all
`x ∈ ℝ^n` (`main.tex` line 556). -/
theorem norm_gradient_steinKernelMatrix_le {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : ContDiff ℝ 2 f)
    (hH : ∀ y, TauCeti.PDE.eucHsSq (fderiv ℝ (gradient f) y) ≤ 1)
    (i j : Fin n) (x : EuclideanSpace ℝ (Fin n)) :
    ‖gradient (fun y ↦ steinKernelMatrix f y i j) x‖ ≤ 5 / 2 := by
  by_cases hx : x = 0
  · subst hx
    by_cases hd : DifferentiableAt ℝ (fun y ↦ steinKernelMatrix f y i j) 0
    · rw [show ‖gradient (fun y ↦ steinKernelMatrix f y i j) 0‖ =
          ‖fderiv ℝ (fun y ↦ steinKernelMatrix f y i j) 0‖ by simp [gradient]]
      refine (ContinuousLinearMap.opNorm_le_bound _ (by positivity : (0 : ℝ) ≤ 1 / 2)
        fun v ↦ ?_).trans (by norm_num)
      by_cases hv : v = 0
      · subst hv; simp
      · have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
        refine le_of_forall_pos_le_add fun ε hε ↦ ?_
        have hεv : 0 < ε / ‖v‖ := div_pos hε hv_pos
        obtain ⟨r, hr_pos, hr⟩ :=
          Metric.eventually_nhds_iff_ball.mp (hd.hasFDerivAt.isLittleO.bound hεv)
        let t : ℝ := r / (2 * ‖v‖)
        have ht_pos : 0 < t := by dsimp [t]; positivity
        have htv_ne : t • v ≠ 0 := smul_ne_zero ht_pos.ne' hv
        have htv_norm : ‖t • v‖ = t * ‖v‖ := by rw [norm_smul, Real.norm_of_nonneg ht_pos.le]
        have htv_mem : t • v ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r := by
          rw [Metric.mem_ball, dist_zero_right, htv_norm]
          dsimp [t]
          have : r / (2 * ‖v‖) * ‖v‖ = r / 2 := by field_simp [hv_pos.ne']
          linarith
        have hlittle := hr (t • v) htv_mem
        rw [steinKernelMatrix_zero, Matrix.zero_apply, sub_zero, sub_zero, map_smul, smul_eq_mul,
          Real.norm_eq_abs, htv_norm] at hlittle
        have hg_bd : |steinKernelMatrix f (t • v) i j| ≤ t * ((1 / 2 : ℝ) * ‖v‖) := by
          simp only [steinKernelMatrix_def, htv_ne, ↓reduceIte, Matrix.of_apply]
          have hpos : 0 < ‖t • v‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr htv_ne)
          rw [abs_div, abs_mul, abs_of_pos hpos, div_le_iff₀ hpos]
          have hi : |(t • v) i| ≤ ‖t • v‖ := PiLp.norm_apply_le (t • v) i
          have hj := abs_barbourCenteredSol_coord_le_half_sq hf hH (t • v) j
          calc |(t • v) i| * |barbourCenteredSol f (t • v) j|
              ≤ ‖t • v‖ * ((1 / 2 : ℝ) * ‖t • v‖ ^ 2) :=
                mul_le_mul hi hj (abs_nonneg _) (norm_nonneg _)
            _ = t * ((1 / 2 : ℝ) * ‖v‖) * ‖t • v‖ ^ 2 := by rw [htv_norm]; ring
        have htri : t * |fderiv ℝ (fun y ↦ steinKernelMatrix f y i j) 0 v| ≤
            t * ((1 / 2 : ℝ) * ‖v‖ + ε) := by
          have habs : |t * fderiv ℝ (fun y ↦ steinKernelMatrix f y i j) 0 v| ≤
              |steinKernelMatrix f (t • v) i j| +
                |steinKernelMatrix f (t • v) i j -
                  t * fderiv ℝ (fun y ↦ steinKernelMatrix f y i j) 0 v| := by
            have := abs_sub (steinKernelMatrix f (t • v) i j)
              (steinKernelMatrix f (t • v) i j -
                t * fderiv ℝ (fun y ↦ steinKernelMatrix f y i j) 0 v)
            simpa using this
          rw [abs_mul, abs_of_pos ht_pos] at habs
          have hε_cancel : ε / ‖v‖ * (t * ‖v‖) = t * ε := by field_simp [hv_pos.ne']
          linarith
        rw [Real.norm_eq_abs]
        exact le_of_mul_le_mul_left htri ht_pos
    · rw [gradient, fderiv_zero_of_not_differentiableAt hd, map_zero, norm_zero]
      norm_num
  · have hs : 0 < ‖x‖ ^ 2 + 0 := by simpa using sq_pos_of_pos (norm_pos_iff.mpr hx)
    have hgrad_q := hasGradientAt_quotient_coord hf hH hs.ne' i j
    have hev : (fun y ↦ steinKernelMatrix f y i j) =ᶠ[𝓝 x]
        fun y ↦ (y i * barbourCenteredSol f y j) / (‖y‖ ^ 2 + 0) := by
      filter_upwards [isOpen_ne.mem_nhds hx] with y hy
      simp [steinKernelMatrix_def, hy]
    rw [(hgrad_q.congr_of_eventuallyEq hev).gradient]
    exact norm_quotient_grad_vec_le hf hH le_rfl hs i j

/-- Entrywise $L^2(\mu)$ gradient bound `‖∇[V]_{ij}‖_{L^2(μ)} ≤ 5 / 2` (`main.tex` line 562). -/
theorem l2Norm_gradient_steinKernelMatrix_le {n : ℕ} {μ : Measure (EuclideanSpace ℝ (Fin n))}
    [IsProbabilityMeasure μ] {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : ContDiff ℝ 2 f)
    (hH : ∀ y, TauCeti.PDE.eucHsSq (fderiv ℝ (gradient f) y) ≤ 1) (i j : Fin n) :
    Real.sqrt (∫ x, ‖gradient (fun y ↦ steinKernelMatrix f y i j) x‖ ^ 2 ∂μ) ≤ 5 / 2 := by
  have hmeas : Measurable (gradient (fun y ↦ steinKernelMatrix f y i j)) :=
    (InnerProductSpace.toDual ℝ _).symm.continuous.measurable.comp (measurable_fderiv ℝ _)
  have hpt (x : EuclideanSpace ℝ (Fin n)) :
      ‖gradient (fun y ↦ steinKernelMatrix f y i j) x‖ ^ 2 ≤ (5 / 2 : ℝ) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) (norm_gradient_steinKernelMatrix_le hf hH i j x) 2
  have hint : Integrable (fun x ↦ ‖gradient (fun y ↦ steinKernelMatrix f y i j) x‖ ^ 2) μ :=
    Integrable.of_bound (hmeas.norm.pow_const 2).aestronglyMeasurable ((5 / 2 : ℝ) ^ 2)
      (ae_of_all _ fun x ↦ by rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hpt x)
  rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 5 / 2)]
  exact Real.sqrt_le_sqrt ((integral_mono hint (integrable_const _) hpt).trans_eq (by simp))

end SteinKernelMatrix

/-! ### 2. Smooth Regularized Stein Identity and Main Stability Theorem -/

section MainStability

private lemma steinKernelMatrixReg_properties {n : ℕ} {δ : ℝ} (hδ : 0 < δ)
    {μ : Measure (EuclideanSpace ℝ (Fin n))} [IsProbabilityMeasure μ]
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : ContDiff ℝ 2 f)
    (hH : ∀ y, TauCeti.PDE.eucHsSq (fderiv ℝ (gradient f) y) ≤ 1) :
    (∀ i j, Integrable (fun x ↦ steinKernelMatrixReg δ f x i j) μ) ∧
    (∀ i j, Differentiable ℝ (fun x ↦ steinKernelMatrixReg δ f x i j)) ∧
    (∀ i j, MemLp (gradient (fun y ↦ steinKernelMatrixReg δ f y i j)) 2 μ) ∧
    (∑ i : Fin n, ∑ j : Fin n,
        Real.sqrt (∫ x, ‖gradient (fun y ↦ steinKernelMatrixReg δ f y i j) x‖ ^ 2 ∂μ)) ≤
      (5 / 2 : ℝ) * (n : ℝ) ^ 2 := by
  have hφ_cd : ContDiff ℝ 2 (barbourCenteredSol f) :=
    (barbourCenteredSol_stein_pde hf ⟨1, hH⟩).1
  have hs_pos (x : EuclideanSpace ℝ (Fin n)) : 0 < ‖x‖ ^ 2 + δ ^ 2 := by positivity
  have hgrad_at (i j : Fin n) (x : EuclideanSpace ℝ (Fin n)) :=
    hasGradientAt_quotient_coord hf hH (hs_pos x).ne' i j
  have hdiff (i j : Fin n) : Differentiable ℝ (fun x ↦ steinKernelMatrixReg δ f x i j) :=
    fun x ↦ (hgrad_at i j x).differentiableAt
  have hint (i j : Fin n) : Integrable (fun x ↦ steinKernelMatrixReg δ f x i j) μ := by
    refine Integrable.of_bound (hdiff i j).continuous.aestronglyMeasurable 1
      (ae_of_all _ fun x ↦ ?_)
    rw [Real.norm_eq_abs, steinKernelMatrixReg_apply, abs_div, abs_mul,
      abs_of_pos (hs_pos x), div_le_one (hs_pos x)]
    have hi : |x i| ≤ ‖x‖ := PiLp.norm_apply_le x i
    have hj : |barbourCenteredSol f x j| ≤ ‖x‖ :=
      (PiLp.norm_apply_le (barbourCenteredSol f x) j).trans
        (norm_barbourCenteredSol_le hf hH x)
    calc |x i| * |barbourCenteredSol f x j| ≤ ‖x‖ * ‖x‖ :=
          mul_le_mul hi hj (abs_nonneg _) (norm_nonneg _)
      _ ≤ ‖x‖ ^ 2 + δ ^ 2 := by nlinarith [sq_nonneg δ]
  have hgrad_bd (i j : Fin n) (x : EuclideanSpace ℝ (Fin n)) :
      ‖gradient (fun y ↦ steinKernelMatrixReg δ f y i j) x‖ ≤ 5 / 2 := by
    have heq : gradient (fun y ↦ steinKernelMatrixReg δ f y i j) x = _ :=
      (hgrad_at i j x).gradient
    rw [heq]
    exact norm_quotient_grad_vec_le hf hH (sq_nonneg δ) (hs_pos x) i j
  have hgrad_meas (i j : Fin n) :
      Measurable (gradient (fun y ↦ steinKernelMatrixReg δ f y i j)) :=
    (InnerProductSpace.toDual ℝ _).symm.continuous.measurable.comp (measurable_fderiv ℝ _)
  have hgrad_lp (i j : Fin n) :
      MemLp (gradient (fun y ↦ steinKernelMatrixReg δ f y i j)) 2 μ :=
    MemLp.of_bound (hgrad_meas i j).aestronglyMeasurable (5 / 2) (ae_of_all _ (hgrad_bd i j))
  have hsum_le :
      (∑ i : Fin n, ∑ j : Fin n,
        Real.sqrt (∫ x, ‖gradient (fun y ↦ steinKernelMatrixReg δ f y i j) x‖ ^ 2 ∂μ)) ≤
      (5 / 2 : ℝ) * (n : ℝ) ^ 2 := by
    have hentry (i j : Fin n) :
        Real.sqrt (∫ x, ‖gradient (fun y ↦ steinKernelMatrixReg δ f y i j) x‖ ^ 2 ∂μ) ≤ 5 / 2 := by
      have hsq_int := (memLp_two_iff_integrable_sq_norm
        (hgrad_lp i j).aestronglyMeasurable).mp (hgrad_lp i j)
      have hpt (x : EuclideanSpace ℝ (Fin n)) :
          ‖gradient (fun y ↦ steinKernelMatrixReg δ f y i j) x‖ ^ 2 ≤ (5 / 2 : ℝ) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) (hgrad_bd i j x) 2
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 5 / 2)]
      exact Real.sqrt_le_sqrt ((integral_mono hsq_int (integrable_const _) hpt).trans_eq (by simp))
    calc (∑ i : Fin n, ∑ j : Fin n,
          Real.sqrt (∫ x, ‖gradient (fun y ↦ steinKernelMatrixReg δ f y i j) x‖ ^ 2 ∂μ))
        ≤ ∑ _i : Fin n, ∑ _j : Fin n, (5 / 2 : ℝ) :=
          Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ hentry i j
      _ = (5 / 2 : ℝ) * (n : ℝ) ^ 2 := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          ring
  exact ⟨hint, hdiff, hgrad_lp, hsum_le⟩

private lemma steinKernelMatrixReg_defect_formula {n : ℕ} {δ : ℝ} (hδ : 0 < δ)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : ContDiff ℝ 2 f)
    (hH : ∀ y, TauCeti.PDE.eucHsSq (fderiv ℝ (gradient f) y) ≤ 1)
    (x : EuclideanSpace ℝ (Fin n)) :
    let V := steinKernelMatrixReg δ f
    let φ := barbourCenteredSol f
    let s : ℝ := ‖x‖ ^ 2 + δ ^ 2
    (∑ i : Fin n, ∑ j : Fin n, (x i * x j - if i = j then 1 else 0) * V x i j) -
        steinMatrixOp V x =
      (‖x‖ ^ 2 / s - 2 * δ ^ 2 / s ^ 2) * ⟪x, φ x⟫_ℝ -
        (‖x‖ ^ 2 / s) *
          LinearMap.trace ℝ (EuclideanSpace ℝ (Fin n)) (fderiv ℝ φ x).toLinearMap := by
  intro V φ s
  have hs_pos : 0 < s := by dsimp [s]; positivity
  have hs_ne : s ≠ 0 := hs_pos.ne'
  have hφ_diff : Differentiable ℝ φ :=
    (barbourCenteredSol_stein_pde hf ⟨1, hH⟩).1.differentiable (by decide)
  have hnorm_sq : ∑ i : Fin n, x i ^ 2 = ‖x‖ ^ 2 := (EuclideanSpace.real_norm_sq_eq x).symm
  have hinner_xφ : ∑ j : Fin n, x j * φ x j = ⟪x, φ x⟫_ℝ := by
    rw [PiLp.inner_apply]
    exact Finset.sum_congr rfl fun j _ ↦ by simp [mul_comm]
  have hsum1 :
      (∑ i : Fin n, ∑ j : Fin n, (x i * x j - if i = j then 1 else 0) * V x i j) =
        ((‖x‖ ^ 2 - 1) / s) * ⟪x, φ x⟫_ℝ := by
    have hpt (i j : Fin n) :
        (x i * x j - if i = j then 1 else 0) * V x i j =
          x i ^ 2 * ((x j * φ x j) / s) - if i = j then (x i * φ x i) / s else 0 := by
      dsimp [V]
      rw [steinKernelMatrixReg_apply]
      by_cases hij : i = j
      · subst hij; simp only [↓reduceIte]; ring
      · simp only [hij, ↓reduceIte]; ring
    simp_rw [hpt, Finset.sum_sub_distrib, ← Finset.mul_sum]
    have hite (i : Fin n) :
        (∑ j : Fin n, if i = j then (x i * φ x i) / s else 0) = (x i * φ x i) / s := by simp
    have hdiag : (∑ i : Fin n, ∑ j : Fin n, if i = j then (x i * φ x i) / s else 0) =
        ⟪x, φ x⟫_ℝ / s := by
      rw [Finset.sum_congr rfl fun i _ ↦ hite i, ← Finset.sum_div, hinner_xφ]
    rw [← Finset.sum_mul, hnorm_sq, ← Finset.sum_div, hinner_xφ, hdiag]
    field_simp [hs_ne]
  have htrace_eq :
      (∑ j : Fin n, gradient (fun y ↦ φ y j) x j) =
        LinearMap.trace ℝ (EuclideanSpace ℝ (Fin n)) (fderiv ℝ φ x).toLinearMap := by
    let b := EuclideanSpace.basisFun (Fin n) ℝ
    rw [LinearMap.trace_eq_sum_inner (fderiv ℝ φ x).toLinearMap b]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hbj : b j = EuclideanSpace.single j (1 : ℝ) := EuclideanSpace.basisFun_apply (Fin n) ℝ j
    have hcomp : (fun y ↦ φ y j) = (EuclideanSpace.proj (𝕜 := ℝ) j) ∘ φ := rfl
    rw [← fderiv_apply_single_eq_gradient, hcomp,
      ((EuclideanSpace.proj (𝕜 := ℝ) j).hasFDerivAt.comp x (hφ_diff x).hasFDerivAt).fderiv,
      ContinuousLinearMap.comp_apply, PiLp.proj_apply, hbj,
      EuclideanSpace.inner_single_left, RCLike.conj_to_real, one_mul]
    rfl
  have hsum2 :
      steinMatrixOp V x =
        (-(2 * ‖x‖ ^ 2 / s ^ 2) + 1 / s) * ⟪x, φ x⟫_ℝ +
          (‖x‖ ^ 2 / s) *
            LinearMap.trace ℝ (EuclideanSpace ℝ (Fin n)) (fderiv ℝ φ x).toLinearMap := by
    rw [steinMatrixOp_eq_sum_gradient]
    have hgj (i j : Fin n) :
        x i * gradient (fun y ↦ V y i j) x j =
          -(2 * x i ^ 2 * ((x j * φ x j) / s ^ 2)) +
            (if i = j then (x i * φ x i) / s else 0) +
            (x i ^ 2 / s) * gradient (fun y ↦ φ y j) x j := by
      have hg := (hasGradientAt_quotient_coord hf hH hs_ne i j).gradient
      change x i * gradient (fun y ↦ (y i * φ y j) / (‖y‖ ^ 2 + δ ^ 2)) x j = _
      rw [hg]
      simp only [PiLp.add_apply, PiLp.neg_apply, PiLp.smul_apply, smul_eq_mul,
        PiLp.single_apply]
      dsimp only [s, φ] at hs_ne ⊢
      by_cases hij : i = j
      · subst hij; simp only [↓reduceIte]; field_simp [hs_ne]
      · simp only [hij, Ne.symm hij, ↓reduceIte]; field_simp [hs_ne]; ring
    simp_rw [hgj, Finset.sum_add_distrib, Finset.sum_neg_distrib]
    have ht1 : -(∑ i : Fin n, ∑ j : Fin n, 2 * x i ^ 2 * ((x j * φ x j) / s ^ 2)) =
        -(2 * ‖x‖ ^ 2 / s ^ 2) * ⟪x, φ x⟫_ℝ := by
      have hs1 : (∑ i : Fin n, ∑ j : Fin n, 2 * x i ^ 2 * ((x j * φ x j) / s ^ 2)) =
          (2 * ∑ i : Fin n, x i ^ 2) * ((∑ j : Fin n, x j * φ x j) / s ^ 2) := by
        simp_rw [mul_assoc, ← Finset.mul_sum, ← Finset.sum_mul, ← Finset.sum_div]
      rw [hs1, hnorm_sq, hinner_xφ]
      ring
    have hite2 (i : Fin n) :
        (∑ j : Fin n, if i = j then (x i * φ x i) / s else 0) = (x i * φ x i) / s := by simp
    have ht2 : (∑ i : Fin n, ∑ j : Fin n, if i = j then (x i * φ x i) / s else 0) =
        (1 / s) * ⟪x, φ x⟫_ℝ := by
      rw [Finset.sum_congr rfl fun i _ ↦ hite2 i, ← Finset.sum_div, hinner_xφ]
      ring
    have ht3 : (∑ i : Fin n, ∑ j : Fin n, (x i ^ 2 / s) * gradient (fun y ↦ φ y j) x j) =
        (‖x‖ ^ 2 / s) *
          LinearMap.trace ℝ (EuclideanSpace ℝ (Fin n)) (fderiv ℝ φ x).toLinearMap := by
      have hs3 : (∑ i : Fin n, ∑ j : Fin n, (x i ^ 2 / s) * gradient (fun y ↦ φ y j) x j) =
          ((∑ i : Fin n, x i ^ 2) / s) * ∑ j : Fin n, gradient (fun y ↦ φ y j) x j := by
        rw [Finset.sum_div, Finset.sum_mul]
        exact Finset.sum_congr rfl fun i _ ↦ (Finset.mul_sum _ _ _).symm
      rw [hs3, hnorm_sq, htrace_eq]
    rw [ht1, ht2, ht3]
    ring
  rw [hsum1, hsum2]
  field_simp [hs_ne]
  ring

private lemma integrable_of_contDiff_two_eucHsSq_le_general {n : ℕ}
    {ν : Measure (EuclideanSpace ℝ (Fin n))} [IsFiniteMeasure ν]
    (hν : MemLp (id : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) 2 ν)
    {g : EuclideanSpace ℝ (Fin n) → ℝ} (hg : ContDiff ℝ 2 g)
    (hHg : ∃ M, ∀ y, TauCeti.PDE.eucHsSq (fderiv ℝ (gradient g) y) ≤ M) :
    Integrable g ν := by
  obtain ⟨M, hM⟩ := hHg
  have h1 : Integrable (fun x : EuclideanSpace ℝ (Fin n) ↦ ‖x‖) ν :=
    (hν.integrable one_le_two).norm
  have h2 : Integrable (fun x : EuclideanSpace ℝ (Fin n) ↦ ‖x‖ ^ 2) ν :=
    (memLp_two_iff_integrable_sq_norm hν.aestronglyMeasurable).mp hν
  exact (((integrable_const |g 0|).add (h1.const_mul ‖gradient g 0‖)).add
    (h2.const_mul ((1 / 2) * (Real.sqrt M + 1)))).mono' hg.continuous.aestronglyMeasurable
    (ae_of_all _ fun x ↦ by
      rw [Real.norm_eq_abs]
      exact abs_le_quadratic_of_eucHsSq_le hg hM x)

/-- Finite-constant quantitative Zolotarev stability of the Poincaré--Korn constant
(`main.tex` lines 163--169, 565--575). -/
theorem zolotarevDist2_stdGaussian_le_of_ne_top {n : ℕ} (hn : 2 ≤ n)
    {μ : Measure (EuclideanSpace ℝ (Fin n))} (hμ : MomentAssumption μ)
    (hfin : poincareKornConstant μ ≠ ⊤) :
    zolotarevDist2 μ (stdGaussian (EuclideanSpace ℝ (Fin n))) ≤
      ENNReal.ofReal
        (stabilityConst * (n : ℝ) ^ 2 *
          Real.sqrt
            ((poincareKornConstant μ).toReal * ((poincareKornConstant μ).toReal - 1))) := by
  have _ := hμ.isProbabilityMeasure
  let γ := stdGaussian (EuclideanSpace ℝ (Fin n))
  let C : ℝ := (poincareKornConstant μ).toReal
  have hC1 : 1 ≤ C := one_le_toReal_poincareKornConstant hn hμ hfin
  have hrad_nn : 0 ≤ C * (C - 1) := mul_nonneg (zero_le_one.trans hC1) (sub_nonneg.mpr hC1)
  refine zolotarevDist2_le_of_forall fun f hf hH _ _ ↦ ?_
  obtain ⟨hφ_cd, hφ0, hdφ0, _, hpde⟩ := barbourCenteredSol_stein_pde hf ⟨1, hH⟩
  let φ := barbourCenteredSol f
  let T : EuclideanSpace ℝ (Fin n) → ℝ :=
    fun x ↦ LinearMap.trace ℝ (EuclideanSpace ℝ (Fin n)) (fderiv ℝ φ x).toLinearMap
  let δ : ℕ → ℝ := fun k ↦ ((k : ℝ) + 1)⁻¹
  have hδ_pos (k : ℕ) : 0 < δ k := by dsimp [δ]; positivity
  let S : ℕ → EuclideanSpace ℝ (Fin n) → ℝ := fun k x ↦
    (∑ i : Fin n, ∑ j : Fin n,
        (x i * x j - if i = j then 1 else 0) * steinKernelMatrixReg (δ k) f x i j) -
      steinMatrixOp (steinKernelMatrixReg (δ k) f) x
  have hS_int_le (k : ℕ) :
      |∫ x, S k x ∂μ| ≤ stabilityConst * (n : ℝ) ^ 2 * Real.sqrt (C * (C - 1)) := by
    obtain ⟨hV_int, hV_diff, hV_grad, hsum_le⟩ :=
      steinKernelMatrixReg_properties (μ := μ) (hδ_pos k) hf hH
    have h1 := approx_stein_identity hn hμ hfin hV_int hV_diff hV_grad
    have h2 := integral_sub
      (integrable_xxSubId_mul_of_memLp_gradient hn hμ hfin hV_int hV_diff hV_grad)
      (integrable_steinMatrixOp hμ hV_grad)
    rw [← h2] at h1
    refine h1.trans ?_
    have hnonneg : 0 ≤ approxSteinConst * Real.sqrt (C * (C - 1)) :=
      mul_nonneg (by rw [approxSteinConst_def]; positivity) (Real.sqrt_nonneg _)
    calc approxSteinConst * Real.sqrt (C * (C - 1)) *
          ∑ i : Fin n, ∑ j : Fin n,
            Real.sqrt (∫ x, ‖gradient (fun y ↦ steinKernelMatrixReg (δ k) f y i j) x‖ ^ 2 ∂μ)
        ≤ approxSteinConst * Real.sqrt (C * (C - 1)) * ((5 / 2 : ℝ) * (n : ℝ) ^ 2) :=
          mul_le_mul_of_nonneg_left hsum_le hnonneg
      _ = stabilityConst * (n : ℝ) ^ 2 * Real.sqrt (C * (C - 1)) := by
          rw [stabilityConst_def]; ring
  have hT_bd (x : EuclideanSpace ℝ (Fin n)) : |T x| ≤ (n : ℝ) * ‖x‖ := by
    let b := EuclideanSpace.basisFun (Fin n) ℝ
    dsimp [T]
    rw [LinearMap.trace_eq_sum_inner (fderiv ℝ φ x).toLinearMap b]
    calc |∑ j : Fin n, ⟪b j, (fderiv ℝ φ x).toLinearMap (b j)⟫_ℝ|
        ≤ ∑ j : Fin n, |⟪b j, (fderiv ℝ φ x).toLinearMap (b j)⟫_ℝ| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _j : Fin n, ‖x‖ := Finset.sum_le_sum fun j _ ↦ by
          calc |⟪b j, fderiv ℝ φ x (b j)⟫_ℝ|
              ≤ ‖b j‖ * ‖fderiv ℝ φ x (b j)‖ := abs_real_inner_le_norm _ _
            _ ≤ ‖b j‖ * (‖fderiv ℝ φ x‖ * ‖b j‖) :=
                mul_le_mul_of_nonneg_left ((fderiv ℝ φ x).le_opNorm _) (norm_nonneg _)
            _ = ‖fderiv ℝ φ x‖ := by rw [b.orthonormal.1 j, one_mul, mul_one]
            _ ≤ ‖x‖ := norm_fderiv_barbourCenteredSol_le hf hH x
      _ = (n : ℝ) * ‖x‖ := by simp [nsmul_eq_mul]
  let dom : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ ‖x‖ ^ 2 + ((n : ℝ) + 1) * ‖x‖
  have hdom_int : Integrable dom μ :=
    ((memLp_two_iff_integrable_sq_norm hμ.memLp_id_two.aestronglyMeasurable).mp
      hμ.memLp_id_two).add (hμ.integrable_id.norm.const_mul ((n : ℝ) + 1))
  have hS_meas (k : ℕ) : AEStronglyMeasurable (S k) μ := by
    obtain ⟨hV_int, hV_diff, hV_grad, _⟩ :=
      steinKernelMatrixReg_properties (μ := μ) (hδ_pos k) hf hH
    exact ((integrable_xxSubId_mul_of_memLp_gradient hn hμ hfin hV_int hV_diff hV_grad).sub
      (integrable_steinMatrixOp hμ hV_grad)).aestronglyMeasurable
  have hS_dom (k : ℕ) (x : EuclideanSpace ℝ (Fin n)) : ‖S k x‖ ≤ dom x := by
    rw [Real.norm_eq_abs]
    dsimp only [S]
    rw [steinKernelMatrixReg_defect_formula (hδ_pos k) hf hH x]
    let sk : ℝ := ‖x‖ ^ 2 + δ k ^ 2
    have hsk_pos : 0 < sk := by dsimp [sk]; positivity
    have h1 : |(‖x‖ ^ 2 / sk) * ⟪x, φ x⟫_ℝ| ≤ ‖x‖ ^ 2 := by
      rw [abs_mul, abs_div, abs_of_nonneg (sq_nonneg ‖x‖), abs_of_pos hsk_pos]
      have hdiv : ‖x‖ ^ 2 / sk ≤ 1 :=
        (div_le_one hsk_pos).mpr (by dsimp [sk]; linarith [sq_nonneg (δ k)])
      have hin : |⟪x, φ x⟫_ℝ| ≤ ‖x‖ ^ 2 :=
        (abs_real_inner_le_norm x (φ x)).trans
          ((mul_le_mul_of_nonneg_left (norm_barbourCenteredSol_le hf hH x)
            (norm_nonneg x)).trans_eq (sq ‖x‖).symm)
      exact (mul_le_mul hdiv hin (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
    have h2 : |(2 * δ k ^ 2 / sk ^ 2) * ⟪x, φ x⟫_ℝ| ≤ ‖x‖ := by
      rw [abs_mul, abs_div, abs_of_pos (by positivity : 0 < 2 * δ k ^ 2),
        abs_of_pos (sq_pos_of_pos hsk_pos), div_mul_eq_mul_div,
        div_le_iff₀ (sq_pos_of_pos hsk_pos)]
      have hin : |⟪x, φ x⟫_ℝ| ≤ (1 / 2 : ℝ) * ‖x‖ ^ 3 :=
        (abs_real_inner_le_norm x (φ x)).trans
          ((mul_le_mul_of_nonneg_left (norm_barbourCenteredSol_le_half_sq hf hH x)
            (norm_nonneg x)).trans_eq (by ring))
      calc 2 * δ k ^ 2 * |⟪x, φ x⟫_ℝ|
          ≤ 2 * δ k ^ 2 * ((1 / 2 : ℝ) * ‖x‖ ^ 3) :=
            mul_le_mul_of_nonneg_left hin (by positivity)
        _ = ‖x‖ * (δ k ^ 2 * ‖x‖ ^ 2) := by ring
        _ ≤ ‖x‖ * sk ^ 2 :=
            mul_le_mul_of_nonneg_left
              (by nlinarith [show sk = ‖x‖ ^ 2 + δ k ^ 2 from rfl, sq_nonneg ‖x‖, sq_nonneg (δ k)])
              (norm_nonneg x)
    have h3 : |(‖x‖ ^ 2 / sk) * T x| ≤ (n : ℝ) * ‖x‖ := by
      rw [abs_mul, abs_div, abs_of_nonneg (sq_nonneg ‖x‖), abs_of_pos hsk_pos]
      have hdiv : ‖x‖ ^ 2 / sk ≤ 1 :=
        (div_le_one hsk_pos).mpr (by dsimp [sk]; linarith [sq_nonneg (δ k)])
      exact (mul_le_mul hdiv (hT_bd x) (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
    have hrew : (‖x‖ ^ 2 / sk - 2 * δ k ^ 2 / sk ^ 2) * ⟪x, φ x⟫_ℝ - (‖x‖ ^ 2 / sk) * T x =
        ((‖x‖ ^ 2 / sk) * ⟪x, φ x⟫_ℝ - (2 * δ k ^ 2 / sk ^ 2) * ⟪x, φ x⟫_ℝ) -
          (‖x‖ ^ 2 / sk) * T x := by ring
    rw [hrew]
    calc |((‖x‖ ^ 2 / sk) * ⟪x, φ x⟫_ℝ - (2 * δ k ^ 2 / sk ^ 2) * ⟪x, φ x⟫_ℝ) -
          (‖x‖ ^ 2 / sk) * T x|
        ≤ |(‖x‖ ^ 2 / sk) * ⟪x, φ x⟫_ℝ - (2 * δ k ^ 2 / sk ^ 2) * ⟪x, φ x⟫_ℝ| +
            |(‖x‖ ^ 2 / sk) * T x| := abs_sub _ _
      _ ≤ (|(‖x‖ ^ 2 / sk) * ⟪x, φ x⟫_ℝ| + |(2 * δ k ^ 2 / sk ^ 2) * ⟪x, φ x⟫_ℝ|) +
            |(‖x‖ ^ 2 / sk) * T x| := add_le_add (abs_sub _ _) le_rfl
      _ ≤ (‖x‖ ^ 2 + ‖x‖) + (n : ℝ) * ‖x‖ := by linarith
      _ = dom x := by dsimp [dom]; ring
  have hS_pt (x : EuclideanSpace ℝ (Fin n)) :
      Tendsto (fun k ↦ S k x) atTop (𝓝 (⟪x, φ x⟫_ℝ - T x)) := by
    have hform (k : ℕ) : S k x =
        (‖x‖ ^ 2 / (‖x‖ ^ 2 + δ k ^ 2) - 2 * δ k ^ 2 / (‖x‖ ^ 2 + δ k ^ 2) ^ 2) * ⟪x, φ x⟫_ℝ -
          (‖x‖ ^ 2 / (‖x‖ ^ 2 + δ k ^ 2)) * T x :=
      steinKernelMatrixReg_defect_formula (hδ_pos k) hf hH x
    simp_rw [hform]
    by_cases hx : x = 0
    · subst hx
      simp [φ, T, hφ0, hdφ0]
    · have hnx_ne : ‖x‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hx)
      have hδ0 : Tendsto δ atTop (𝓝 0) := by
        simpa [δ, one_div] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
      have hδ2 : Tendsto (fun k ↦ δ k ^ 2) atTop (𝓝 0) := by simpa using hδ0.pow 2
      have hden : Tendsto (fun k ↦ ‖x‖ ^ 2 + δ k ^ 2) atTop (𝓝 (‖x‖ ^ 2)) := by
        simpa using tendsto_const_nhds.add hδ2
      have hq1 : Tendsto (fun k ↦ ‖x‖ ^ 2 / (‖x‖ ^ 2 + δ k ^ 2)) atTop (𝓝 1) := by
        rw [← div_self hnx_ne]
        exact Filter.Tendsto.div tendsto_const_nhds hden hnx_ne
      have hq2 : Tendsto (fun k ↦ 2 * δ k ^ 2 / (‖x‖ ^ 2 + δ k ^ 2) ^ 2) atTop (𝓝 0) := by
        rw [show (0 : ℝ) = (2 * 0) / (‖x‖ ^ 2) ^ 2 by simp]
        exact Filter.Tendsto.div (hδ2.const_mul 2) (hden.pow 2) (pow_ne_zero 2 hnx_ne)
      simpa using ((hq1.sub hq2).mul_const ⟪x, φ x⟫_ℝ).sub (hq1.mul_const (T x))
  have htend_int : Tendsto (fun k ↦ ∫ x, S k x ∂μ) atTop (𝓝 (∫ x, (⟪x, φ x⟫_ℝ - T x) ∂μ)) :=
    tendsto_integral_of_dominated_convergence dom hS_meas hdom_int
      (fun k ↦ ae_of_all _ (hS_dom k)) (ae_of_all _ hS_pt)
  have hlim_abs : |∫ x, (⟪x, φ x⟫_ℝ - T x) ∂μ| ≤
      stabilityConst * (n : ℝ) ^ 2 * Real.sqrt (C * (C - 1)) :=
    le_of_tendsto htend_int.abs (Eventually.of_forall hS_int_le)
  have hpde_eq : (fun x ↦ ⟪x, φ x⟫_ℝ - T x) =
      fun x ↦ centeredTestFn f x - ∫ z, centeredTestFn f z ∂γ :=
    funext fun x ↦ (hpde x).symm
  have hg_int_μ : Integrable (centeredTestFn f) μ :=
    integrable_of_contDiff_two_eucHsSq_le_general hμ.memLp_id_two (centeredTestFn_contDiff hf)
      (centeredTestFn_hessian_bounded hf ⟨1, hH⟩)
  have hint_eq : ∫ x, (⟪x, φ x⟫_ℝ - T x) ∂μ = ∫ x, f x ∂μ - ∫ z, f z ∂γ := by
    rw [hpde_eq, integral_sub hg_int_μ (integrable_const _), integral_const,
      probReal_univ, one_smul]
    exact integral_sub_centeredTestFn_eq hμ hf ⟨1, hH⟩
  rw [hint_eq] at hlim_abs
  exact (le_abs_self _).trans hlim_abs

/-- **Theorem 1 (Quantitative Zolotarev Stability)** (`\label{thm:MainResult}`,
`main.tex` lines 163--169): for $n \ge 2$, if $\mu$ satisfies `MomentAssumption μ`, then
$C_{PK}(\mu) \ge C_{PK}(\gamma) = 1$ and
$$d_{\mathrm{Zol}, 2}(\mu, \gamma) \le
  c \, n^2 \sqrt{C_{PK}(\mu)(C_{PK}(\mu) - C_{PK}(\gamma))}$$
with $c = \mathrm{stabilityConst} = \frac{5}{2}\left(1 + \frac{10}{\sqrt{3}}\right)$. -/
theorem zolotarevDist2_stdGaussian_le {n : ℕ} (hn : 2 ≤ n)
    {μ : Measure (EuclideanSpace ℝ (Fin n))} (hμ : MomentAssumption μ) :
    let γ := stdGaussian (EuclideanSpace ℝ (Fin n))
    zolotarevDist2 μ γ ≤
      ENNReal.ofReal stabilityConst * (n : ℝ≥0∞) ^ 2 *
        (poincareKornConstant μ * (poincareKornConstant μ - poincareKornConstant γ)) ^
          (1 / 2 : ℝ) := by
  intro γ
  have hγ1 : poincareKornConstant γ = 1 := poincareKornConstant_stdGaussian_euclideanSpace hn
  rw [hγ1]
  by_cases htop : poincareKornConstant μ = ⊤
  · rw [htop, ENNReal.top_sub ENNReal.one_ne_top, ENNReal.top_mul_top,
      ENNReal.top_rpow_of_pos (by norm_num : (0 : ℝ) < 1 / 2), ENNReal.mul_top]
    · exact le_top
    · refine mul_ne_zero (ENNReal.ofReal_pos.mpr stabilityConst_pos).ne' ?_
      exact pow_ne_zero 2 (Nat.cast_ne_zero.mpr (by omega))
  · refine (zolotarevDist2_stdGaussian_le_of_ne_top hn hμ htop).trans_eq ?_
    let C : ℝ := (poincareKornConstant μ).toReal
    have hC1 : 1 ≤ C := one_le_toReal_poincareKornConstant hn hμ htop
    have hC_nn : 0 ≤ C := zero_le_one.trans hC1
    have hsub_nn : 0 ≤ C - 1 := sub_nonneg.mpr hC1
    have hμ_coe : poincareKornConstant μ = ENNReal.ofReal C :=
      (ENNReal.ofReal_toReal htop).symm
    conv_rhs =>
      rw [hμ_coe, ← ENNReal.ofReal_one, ← ENNReal.ofReal_sub C zero_le_one,
        ← ENNReal.ofReal_mul hC_nn,
        ENNReal.ofReal_rpow_of_nonneg (mul_nonneg hC_nn hsub_nn) (by positivity),
        ← Real.sqrt_eq_rpow,
        show (n : ℝ≥0∞) ^ 2 = ENNReal.ofReal ((n : ℝ) ^ 2) by
          rw [ENNReal.ofReal_pow (Nat.cast_nonneg n), ENNReal.ofReal_natCast],
        ← ENNReal.ofReal_mul stabilityConst_pos.le,
        ← ENNReal.ofReal_mul (mul_nonneg stabilityConst_pos.le (sq_nonneg (n : ℝ)))]

/-- Explicit constant-$20$ form of Theorem 1 (`main.tex` line 571):
$d_{\mathrm{Zol}, 2}(\mu, \gamma) \le 20 \, n^2 \sqrt{C_{PK}(\mu)(C_{PK}(\mu) - C_{PK}(\gamma))}$.
-/
theorem zolotarevDist2_stdGaussian_le_twenty {n : ℕ} (hn : 2 ≤ n)
    {μ : Measure (EuclideanSpace ℝ (Fin n))} (hμ : MomentAssumption μ) :
    let γ := stdGaussian (EuclideanSpace ℝ (Fin n))
    zolotarevDist2 μ γ ≤
      20 * (n : ℝ≥0∞) ^ 2 *
        (poincareKornConstant μ * (poincareKornConstant μ - poincareKornConstant γ)) ^
          (1 / 2 : ℝ) := by
  refine (zolotarevDist2_stdGaussian_le hn hμ).trans ?_
  have hc : ENNReal.ofReal stabilityConst ≤ 20 := by
    rw [show (20 : ℝ≥0∞) = ENNReal.ofReal 20 by norm_num]
    exact ENNReal.ofReal_le_ofReal stabilityConst_lt_twenty.le
  gcongr

/-- Combined statement of **Theorem 1** (`\label{thm:MainResult}`, `main.tex` lines 163--169):
for $n \ge 2$ and `MomentAssumption μ`, we have $C_{PK}(\gamma) = 1$, $C_{PK}(\mu) \ge
C_{PK}(\gamma)$, and the quantitative Zolotarev bound. -/
theorem poincareKorn_stability {n : ℕ} (hn : 2 ≤ n)
    {μ : Measure (EuclideanSpace ℝ (Fin n))} (hμ : MomentAssumption μ) :
    let γ := stdGaussian (EuclideanSpace ℝ (Fin n))
    poincareKornConstant γ = 1 ∧
      poincareKornConstant γ ≤ poincareKornConstant μ ∧
      zolotarevDist2 μ γ ≤
        ENNReal.ofReal stabilityConst * (n : ℝ≥0∞) ^ 2 *
          (poincareKornConstant μ * (poincareKornConstant μ - poincareKornConstant γ)) ^
            (1 / 2 : ℝ) := by
  have hγ1 := poincareKornConstant_stdGaussian_euclideanSpace hn
  exact ⟨hγ1, hγ1.trans_le (one_le_poincareKornConstant hn hμ),
    zolotarevDist2_stdGaussian_le hn hμ⟩

/-- **Corollary 1 (Rigidity)** (`main.tex` lines 172--174, resolving Question 1): if $n \ge 2$,
`MomentAssumption μ` holds, and $C_{PK}(\mu) = C_{PK}(\gamma)$, then $\mu = \gamma$. -/
theorem eq_stdGaussian_of_poincareKornConstant_eq {n : ℕ} (hn : 2 ≤ n)
    {μ : Measure (EuclideanSpace ℝ (Fin n))} (hμ : MomentAssumption μ)
    (heq : poincareKornConstant μ =
      poincareKornConstant (stdGaussian (EuclideanSpace ℝ (Fin n)))) :
    μ = stdGaussian (EuclideanSpace ℝ (Fin n)) := by
  have _ := hμ.isProbabilityMeasure
  have hz := zolotarevDist2_stdGaussian_le hn hμ
  dsimp only at hz
  have hγ1 := poincareKornConstant_stdGaussian_euclideanSpace hn
  rw [heq, hγ1, tsub_self, mul_zero, ENNReal.zero_rpow_of_pos (by norm_num : (0 : ℝ) < 1 / 2),
    mul_zero] at hz
  exact zolotarevDist2_eq_zero_iff.mp (nonpos_iff_eq_zero.mp hz)

/-- Equivalence form of **Corollary 1 (Rigidity)** and **Question 1** (`main.tex` lines 144--146,
172--174): under `MomentAssumption μ` in dimension $n \ge 2$, $C_{PK}(\mu) \ge C_{PK}(\gamma)$ and
$C_{PK}(\mu) = C_{PK}(\gamma) \iff \mu = \gamma$. -/
theorem poincareKornConstant_eq_stdGaussian_iff {n : ℕ} (hn : 2 ≤ n)
    {μ : Measure (EuclideanSpace ℝ (Fin n))} (hμ : MomentAssumption μ) :
    poincareKornConstant (stdGaussian (EuclideanSpace ℝ (Fin n))) ≤ poincareKornConstant μ ∧
      (poincareKornConstant μ = poincareKornConstant (stdGaussian (EuclideanSpace ℝ (Fin n))) ↔
        μ = stdGaussian (EuclideanSpace ℝ (Fin n))) :=
  ⟨(poincareKornConstant_stdGaussian_euclideanSpace hn).trans_le
      (one_le_poincareKornConstant hn hμ),
    ⟨eq_stdGaussian_of_poincareKornConstant_eq hn hμ, fun h ↦ h ▸ rfl⟩⟩

/-- **Resolution of Conjecture 1** (`\label{conj:CDHMM}`, `main.tex` lines 118--122): on any
finite-dimensional real inner product space $E$ with $\dim E \ge 2$, if $\varphi \in C^2(E)$
satisfies $\nabla^2 \varphi \ge \mathrm{Id}$ and $d\mu = e^{-\varphi}\,dx$ is centered and
isotropic, then $C_{PK}(\mu) \ge C_{PK}(\gamma)$ with equality if and only if $\mu = \gamma$
(in fact $\mu = \gamma$ unconditionally by Proposition 2). -/
theorem conjecture_cdhmm {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (_hfin : 2 ≤ Module.finrank ℝ E) {φ : E → ℝ} (hφ : ContDiff ℝ 2 φ)
    (hhess : ∀ x v : E, ‖v‖ ^ 2 ≤ ⟪fderiv ℝ (gradient φ) x v, v⟫_ℝ)
    (hμ : IsProbIsotropicMeasure
      (volume.withDensity (fun x ↦ ENNReal.ofReal (Real.exp (-φ x))))) :
    let μ := volume.withDensity (fun x ↦ ENNReal.ofReal (Real.exp (-φ x)))
    poincareKornConstant (stdGaussian E) ≤ poincareKornConstant μ ∧
      (poincareKornConstant μ = poincareKornConstant (stdGaussian E) ↔ μ = stdGaussian E) := by
  have hμ_eq : volume.withDensity (fun x ↦ ENNReal.ofReal (Real.exp (-φ x))) = stdGaussian E :=
    (eq_stdGaussian_of_hessian_ge_id hφ hhess hμ).1
  exact ⟨hμ_eq ▸ le_rfl, ⟨fun _ ↦ hμ_eq, fun h ↦ h ▸ rfl⟩⟩

/-- **Footnote 2 necessity (`main.tex` line 354)**: for any three pairwise distinct coordinates
$i, j, k$, the $(j, k)$-entry of `momentAntisymMatrix μ (candidateField i j)` equals
$\frac{1}{2} \int x_i x_j x_k \, d\mu$, so vanishing of the antisymmetric projection $A_u$ on all
extremal candidate fields forces every mixed third moment $\int x_i x_j x_k \, d\mu$ ($i, j, k$
distinct) to vanish. -/
theorem momentAntisymMatrix_candidateField_distinct {n : ℕ}
    (μ : Measure (EuclideanSpace ℝ (Fin n))) {i j k : Fin n}
    (_hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    momentAntisymMatrix μ (candidateField i j) j k =
      (1 / 2 : ℝ) * ∫ x, x i * x j * x k ∂μ := by
  rw [momentAntisymMatrix_apply]
  congr 1
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  dsimp only
  rw [candidateField_apply, candidateField_apply]
  simp only [_hij, hik, hjk, ↓reduceIte]
  ring

end MainStability

end Papers.arxiv_2405_01441
