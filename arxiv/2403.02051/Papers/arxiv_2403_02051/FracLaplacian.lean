/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Umut Şimşekli, Mert Gürbüzbalaban, Sinan
   Yıldırım, Lingjiong Zhu, "Privacy of SGD under Gaussian or Heavy-Tailed Noise: Guarantees
   without Gradient Clipping", arXiv:2403.02051 (v2), https://arxiv.org/abs/2403.02051. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.FractionalSobolev.FractionalLaplacian
public import Mathlib.Analysis.Matrix.Normed
public import Papers.arxiv_2403_02051.Assumptions

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import TauCeti.MeasureTheory.Integral.NormRpow

/-!
# Lyapunov Derivatives and Fractional Laplacian Bounds (Lemma 23 and Lemma 17)

Establishes the differential-calculus formulas and norm bounds for the polynomial Lyapunov function
$V_p(\theta) = (1 + \|\theta - x\|^2)^{p / 2}$ (Lemma 23) together with the pointwise fractional
Laplacian generator representation and upper bound (Lemma 17) for `arXiv:2403.02051v2`.

## Main declarations

* `Papers.«arxiv-2403.02051».hasFDerivAt_lyapunovV`, `Papers.«arxiv-2403.02051».gradient_lyapunovV`,
  `Papers.«arxiv-2403.02051».hessianLyapunovV`, `Papers.«arxiv-2403.02051».hessianLyapunovV_eq`,
  `Papers.«arxiv-2403.02051».hasDerivAt_deriv_lyapunovV_line`,
  `Papers.«arxiv-2403.02051».lem_v_bounds`: Fréchet derivative, gradient, calculus Hessian matrix,
  directional second derivative, and Frobenius/norm bounds (Lemma 23).
* `Papers.«arxiv-2403.02051».fracLaplacianGenerator`,
  `Papers.«arxiv-2403.02051».fracLaplacianGenerator_eq_integral`,
  `Papers.«arxiv-2403.02051».fracLaplacianGenerator_eq_compensated`,
  `Papers.«arxiv-2403.02051».integrable_second_diff_lyapunovV`,
  `Papers.«arxiv-2403.02051».fracLapConst`, `Papers.«arxiv-2403.02051».fracLapConst_eq`,
  `Papers.«arxiv-2403.02051».lem_fraclap`: $\alpha$-stable Markov generator, symmetric and
  compensated representations, constant $\mathsf{C}$, and Lemma 17.

## Source correspondence

`main.tex` (`arXiv:2403.02051v2`):
* Lemma 23, Eqs. (69)–(70): `gradient_lyapunovV`, `hessianLyapunovV`, `hessianLyapunovV_eq`,
  `hasDerivAt_deriv_lyapunovV_line`, `lem_v_bounds`.
* Eqs. (45)–(46), Lemma 17: `fracLaplacianGenerator`, `fracLaplacianGenerator_eq_compensated`,
  `fracLapConst`, `lem_fraclap`.

## Formalization notes

* In Eq. (45) (line 1162 of `main.tex`), the authors write
  $(-\Delta)^{\alpha/2} f(x) = +C_{d,\alpha}\,\mathrm{p.v.}\int (f(x+y) - f(x))\|y\|^{-(d+\alpha)}
  \,\mathrm{d}y$, which is the Markov generator $-\!(-\Delta)^{\alpha/2}$ of the isotropic
  $\alpha$-stable Lévy process (opposite in sign to
  `TauCeti.RealFracSobolev.fracLaplacianPointwise`). We define `fracLaplacianGenerator α φ x =
  -TauCeti.RealFracSobolev.fracLaplacianPointwise (α / 2) φ x`; Lemma 17 and line 1312 only bound
  $|(-\Delta)^{\alpha/2} V_p|$ in absolute value.
-/

public section

noncomputable section

open Filter MeasureTheory Metric ProbabilityTheory Set
open scoped ENNReal Matrix.Norms.Frobenius NNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2403_02051

/-! ### 1. Gradient, Hessian, and Calculus Bounds for $V_p$ (Lemma 23) -/

section LyapunovCalculus

/-- Exact Fréchet derivative of $V_p(\theta) = (1 + \|\theta - x\|^2)^{p / 2}$ at $\theta$. -/
theorem hasFDerivAt_lyapunovV {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) (p : ℝ)
    (θ : EuclideanSpace ℝ (Fin d)) :
    HasFDerivAt (lyapunovV x p)
      ((p * (1 + ‖θ - x‖ ^ 2) ^ (p / 2 - 1)) • innerSL ℝ (θ - x)) θ := by
  have hsq : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin d) ↦ 1 + ‖w - x‖ ^ 2)
      (2 • innerSL ℝ (θ - x)) θ := by
    simpa using (((hasFDerivAt_id θ).sub_const x).norm_sq).const_add (1 : ℝ)
  have hrpow : HasDerivAt (fun u : ℝ ↦ u ^ (p / 2))
      ((p / 2) * (1 + ‖θ - x‖ ^ 2) ^ (p / 2 - 1)) (1 + ‖θ - x‖ ^ 2) :=
    Real.hasDerivAt_rpow_const (Or.inl (by positivity))
  have hcomp := hrpow.comp_hasFDerivAt θ hsq
  have hfun : (fun w ↦ (1 + ‖w - x‖ ^ 2) ^ (p / 2)) = lyapunovV x p :=
    funext fun w ↦ (lyapunovV_def x p w).symm
  rw [Function.comp_def, hfun] at hcomp
  refine hcomp.congr_fderiv ?_
  ext v
  simp only [smul_apply, innerSL_apply_apply, smul_eq_mul]
  ring

/-- Global differentiability of `lyapunovV x p`. -/
theorem differentiable_lyapunovV {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) (p : ℝ) :
    Differentiable ℝ (lyapunovV x p) :=
  fun θ ↦ (hasFDerivAt_lyapunovV x p θ).differentiableAt

/-- Closed-form gradient of `lyapunovV x p` (Eq. (69)). -/
theorem gradient_lyapunovV {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) (p : ℝ)
    (θ : EuclideanSpace ℝ (Fin d)) :
    gradient (lyapunovV x p) θ = (p * (1 + ‖θ - x‖ ^ 2) ^ (p / 2 - 1)) • (θ - x) := by
  have hgrad : HasGradientAt (lyapunovV x p)
      ((p * (1 + ‖θ - x‖ ^ 2) ^ (p / 2 - 1)) • (θ - x)) θ := by
    rw [hasGradientAt_iff_hasFDerivAt]
    refine (hasFDerivAt_lyapunovV x p θ).congr_fderiv ?_
    ext v
    simp [InnerProductSpace.toDual_apply_apply]
  exact (hgrad.unique (differentiable_lyapunovV x p θ).hasGradientAt).symm

/-- Genuine calculus Hessian matrix of `lyapunovV x p` at $\theta$, defined directly as the matrix
of second partial Fréchet derivatives along the canonical basis vectors (Eq. (70)). -/
def hessianLyapunovV {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) (p : ℝ)
    (θ : EuclideanSpace ℝ (Fin d)) : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun i j ↦
    fderiv ℝ (fun w ↦ fderiv ℝ (lyapunovV x p) w (EuclideanSpace.single j 1)) θ
      (EuclideanSpace.single i 1)

/-- Entrywise characterization of `hessianLyapunovV` as second partial Fréchet derivatives. -/
theorem hessianLyapunovV_apply {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) (p : ℝ)
    (θ : EuclideanSpace ℝ (Fin d)) (i j : Fin d) :
    hessianLyapunovV x p θ i j =
      fderiv ℝ (fun w ↦ fderiv ℝ (lyapunovV x p) w (EuclideanSpace.single j 1)) θ
        (EuclideanSpace.single i 1) := by rfl

private lemma hasFDerivAt_partial_lyapunovV {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) (p : ℝ)
    (θ : EuclideanSpace ℝ (Fin d)) (j : Fin d) :
    HasFDerivAt (fun w ↦ fderiv ℝ (lyapunovV x p) w (EuclideanSpace.single j 1))
      (((p * (p - 2) * (1 + ‖θ - x‖ ^ 2) ^ (p / 2 - 2)) * (θ - x) j) • innerSL ℝ (θ - x) +
        (p * (1 + ‖θ - x‖ ^ 2) ^ (p / 2 - 1)) • EuclideanSpace.proj (𝕜 := ℝ) j) θ := by
  have hfun : (fun w ↦ fderiv ℝ (lyapunovV x p) w (EuclideanSpace.single j 1)) =
      fun w ↦ (p * lyapunovV x (p - 2) w) * (EuclideanSpace.proj (𝕜 := ℝ) j w - x j) := by
    ext w
    rw [(hasFDerivAt_lyapunovV x p w).fderiv, lyapunovV_def]
    simp only [smul_apply, innerSL_apply_apply, EuclideanSpace.inner_single_right, one_mul,
      RCLike.conj_to_real, smul_eq_mul, EuclideanSpace.coe_proj, PiLp.sub_apply]
    rw [show (p - 2) / 2 = p / 2 - 1 by ring]
  rw [hfun]
  have h1 : HasFDerivAt (fun w ↦ p * lyapunovV x (p - 2) w)
      ((p * (p - 2) * (1 + ‖θ - x‖ ^ 2) ^ (p / 2 - 2)) • innerSL ℝ (θ - x)) θ := by
    have h := (hasFDerivAt_lyapunovV x (p - 2) θ).const_mul p
    rwa [show (p - 2) / 2 - 1 = p / 2 - 2 by ring, smul_smul, ← mul_assoc] at h
  have h2 : HasFDerivAt (fun w ↦ EuclideanSpace.proj (𝕜 := ℝ) j w - x j)
      (EuclideanSpace.proj (𝕜 := ℝ) j) θ :=
    (EuclideanSpace.proj (𝕜 := ℝ) j).hasFDerivAt.sub_const (x j)
  refine (h1.mul h2).congr_fderiv ?_
  ext v
  simp only [add_apply, smul_apply, innerSL_apply_apply, EuclideanSpace.coe_proj, smul_eq_mul,
    lyapunovV_def, PiLp.sub_apply]
  rw [show (p - 2) / 2 = p / 2 - 1 by ring]
  ring

/-- Closed-form matrix expression for `hessianLyapunovV` (Eq. (70)). -/
theorem hessianLyapunovV_eq {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) (p : ℝ)
    (θ : EuclideanSpace ℝ (Fin d)) :
    hessianLyapunovV x p θ =
      (p * (1 + ‖θ - x‖ ^ 2) ^ (p / 2 - 1)) • (1 : Matrix (Fin d) (Fin d) ℝ) +
        (p * (p - 2) * (1 + ‖θ - x‖ ^ 2) ^ (p / 2 - 2)) •
          Matrix.vecMulVec (θ - x).ofLp (θ - x).ofLp := by
  ext i j
  rw [hessianLyapunovV_apply, (hasFDerivAt_partial_lyapunovV x p θ j).fderiv]
  simp only [add_apply, smul_apply, innerSL_apply_apply, EuclideanSpace.inner_single_right,
    one_mul, RCLike.conj_to_real, EuclideanSpace.coe_proj, smul_eq_mul, Matrix.add_apply,
    Matrix.smul_apply, Matrix.one_apply, Matrix.vecMulVec_apply, EuclideanSpace.single,
    PiLp.sub_apply]
  by_cases hij : i = j <;> simp [hij] <;> ring

private lemma hasDerivAt_lyapunovV_line {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) (p : ℝ)
    (θ y : EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    HasDerivAt (fun u : ℝ ↦ lyapunovV x p (θ + u • y))
      (⟪gradient (lyapunovV x p) (θ + t • y), y⟫) t := by
  have hline : HasDerivAt (fun u : ℝ ↦ θ + u • y) y t := by
    simpa using ((hasDerivAt_id t).smul_const y).const_add θ
  have hcomp := (hasFDerivAt_lyapunovV x p (θ + t • y)).comp_hasDerivAt t hline
  rw [Function.comp_def] at hcomp
  refine hcomp.congr_deriv ?_
  rw [gradient_lyapunovV, real_inner_smul_left]
  simp only [smul_apply, innerSL_apply_apply, smul_eq_mul]

private lemma hasDerivAt_inner_gradient_lyapunovV_line {d : ℕ} (x : EuclideanSpace ℝ (Fin d))
    (p : ℝ) (θ y : EuclideanSpace ℝ (Fin d)) (s : ℝ) :
    HasDerivAt (fun t : ℝ ↦ ⟪gradient (lyapunovV x p) (θ + t • y), y⟫)
      (∑ i : Fin d, ∑ j : Fin d, hessianLyapunovV x p (θ + s • y) i j * y i * y j) s := by
  have hy : y = ∑ k : Fin d, y k • EuclideanSpace.single k (1 : ℝ) := by
    ext k
    simp [EuclideanSpace.single, Pi.single_apply]
  have hfun : (fun t : ℝ ↦ ⟪gradient (lyapunovV x p) (θ + t • y), y⟫) =
      fun t : ℝ ↦ ∑ j : Fin d,
        fderiv ℝ (lyapunovV x p) (θ + t • y) (EuclideanSpace.single j 1) * y j := by
    ext t
    rw [inner_gradient_left]
    conv_lhs => arg 2; rw [hy]
    rw [map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [map_smul, smul_eq_mul, mul_comm]
  rw [hfun, Finset.sum_comm]
  refine HasDerivAt.fun_sum fun j _ ↦ ?_
  have hline : HasDerivAt (fun t : ℝ ↦ θ + t • y) y s := by
    simpa using ((hasDerivAt_id s).smul_const y).const_add θ
  have hpj := ((hasFDerivAt_partial_lyapunovV x p (θ + s • y) j).comp_hasDerivAt s hline).mul_const
    (y j)
  rw [Function.comp_def] at hpj
  refine hpj.congr_deriv ?_
  rw [← (hasFDerivAt_partial_lyapunovV x p (θ + s • y) j).fderiv]
  conv_lhs => arg 1; arg 2; rw [hy]
  rw [map_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_smul, smul_eq_mul, mul_comm (y.ofLp i), hessianLyapunovV_apply]

/-- Second directional derivative of `lyapunovV x p` along $t \mapsto \theta + t y$ at $t = 0$. -/
theorem hasDerivAt_deriv_lyapunovV_line {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) (p : ℝ)
    (θ y : EuclideanSpace ℝ (Fin d)) :
    HasDerivAt (fun t : ℝ ↦ deriv (fun u : ℝ ↦ lyapunovV x p (θ + u • y)) t)
      (∑ i : Fin d, ∑ j : Fin d, hessianLyapunovV x p θ i j * y i * y j) 0 := by
  have heq : (fun t : ℝ ↦ deriv (fun u : ℝ ↦ lyapunovV x p (θ + u • y)) t) =
      fun t : ℝ ↦ ⟪gradient (lyapunovV x p) (θ + t • y), y⟫ :=
    funext fun t ↦ (hasDerivAt_lyapunovV_line x p θ y t).deriv
  rw [heq]
  simpa using hasDerivAt_inner_gradient_lyapunovV_line x p θ y 0

private lemma frobenius_norm_one (d : ℕ) :
    ‖(1 : Matrix (Fin d) (Fin d) ℝ)‖ = Real.sqrt d := by
  have h := congrArg NNReal.toReal (Matrix.frobenius_nnNorm_one (n := Fin d) (α := ℝ))
  simpa [Real.sqrt_eq_rpow] using h

private lemma frobenius_norm_vecMulVec {d : ℕ} (v : EuclideanSpace ℝ (Fin d)) :
    ‖Matrix.vecMulVec v.ofLp v.ofLp‖ = ‖v‖ ^ 2 := by
  rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow]
  have hsum : (∑ i : Fin d, ∑ j : Fin d, ‖Matrix.vecMulVec v.ofLp v.ofLp i j‖ ^ (2 : ℝ)) =
      (‖v‖ ^ 2) ^ 2 := by
    simp_rw [Matrix.vecMulVec_apply, Real.rpow_two, Real.norm_eq_abs, sq_abs, mul_pow,
      ← Finset.mul_sum, ← Finset.sum_mul, ← EuclideanSpace.real_norm_sq_eq, sq]
  rw [hsum, Real.sqrt_sq (sq_nonneg ‖v‖)]

private lemma abs_quadForm_le_frobenius_mul_sq {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ)
    (y : EuclideanSpace ℝ (Fin d)) :
    |∑ i : Fin d, ∑ j : Fin d, A i j * y i * y j| ≤ ‖A‖ * ‖y‖ ^ 2 := by
  have h1 : |∑ i : Fin d, ∑ j : Fin d, A i j * y i * y j| ≤
      ∑ z : Fin d × Fin d, |A z.1 z.2| * |y z.1 * y z.2| := by
    rw [Fintype.sum_prod_type]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
    exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ by
      rw [mul_assoc, abs_mul])
  have hcs := Real.sum_mul_le_sqrt_mul_sqrt (Finset.univ : Finset (Fin d × Fin d))
    (fun z ↦ |A z.1 z.2|) (fun z ↦ |y z.1 * y z.2|)
  have hA : Real.sqrt (∑ z : Fin d × Fin d, |A z.1 z.2| ^ 2) = ‖A‖ := by
    rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow, Fintype.sum_prod_type]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Real.rpow_two, Real.norm_eq_abs]
  have hy : Real.sqrt (∑ z : Fin d × Fin d, |y z.1 * y z.2| ^ 2) = ‖y‖ ^ 2 := by
    have hsq : (∑ z : Fin d × Fin d, |y z.1 * y z.2| ^ 2) = (‖y‖ ^ 2) ^ 2 := by
      rw [Fintype.sum_prod_type]
      simp_rw [sq_abs, mul_pow, ← Finset.mul_sum, ← Finset.sum_mul,
        ← EuclideanSpace.real_norm_sq_eq, sq]
    rw [hsq, Real.sqrt_sq (sq_nonneg ‖y‖)]
  exact h1.trans (by rwa [hA, hy] at hcs)

/-- **Lemma 23** of `arXiv:2403.02051v2`: for $1 \le p < 2$ and all
$x, \theta \in \mathbb{R}^d$, $\|\nabla V_p(\theta)\| \le p \|\theta - x\|^{p - 1}$ and
$\|\nabla^2 V_p(\theta)\|_{\mathrm{F}} \le p (\sqrt{d} + 2)$. -/
theorem lem_v_bounds {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) {p : ℝ}
    (hp1 : 1 ≤ p) (hp2 : p < 2) (θ : EuclideanSpace ℝ (Fin d)) :
    ‖gradient (lyapunovV x p) θ‖ ≤ p * ‖θ - x‖ ^ (p - 1) ∧
      ‖hessianLyapunovV x p θ‖ ≤ p * (Real.sqrt d + 2) := by
  have hp0 : 0 ≤ p := by linarith
  constructor
  · rw [gradient_lyapunovV, norm_smul, Real.norm_of_nonneg (mul_nonneg hp0 (by positivity))]
    set r : ℝ := ‖θ - x‖
    have hr0 : 0 ≤ r := norm_nonneg _
    rcases hr0.eq_or_lt with hreq | hrpos
    · rw [← hreq, mul_zero]
      exact mul_nonneg hp0 (Real.rpow_nonneg le_rfl _)
    · have hle : (1 + r ^ 2) ^ (p / 2 - 1) ≤ (r ^ 2) ^ (p / 2 - 1) :=
        Real.rpow_le_rpow_of_nonpos (sq_pos_of_pos hrpos) (by linarith) (by linarith)
      calc p * (1 + r ^ 2) ^ (p / 2 - 1) * r
          ≤ p * (r ^ 2) ^ (p / 2 - 1) * r := by gcongr
        _ = p * (r ^ (p - 2) * r) := by
            rw [← Real.rpow_natCast r 2, ← Real.rpow_mul hr0,
              show (2 : ℕ) * (p / 2 - 1) = p - 2 by push_cast; ring]
            ring
        _ = p * r ^ (p - 1) := by
            rw [← Real.rpow_add_one hrpos.ne', show p - 2 + 1 = p - 1 by ring]
  · rw [hessianLyapunovV_eq]
    have htri := norm_add_le
      ((p * (1 + ‖θ - x‖ ^ 2) ^ (p / 2 - 1)) • (1 : Matrix (Fin d) (Fin d) ℝ))
      ((p * (p - 2) * (1 + ‖θ - x‖ ^ 2) ^ (p / 2 - 2)) •
        Matrix.vecMulVec (θ - x).ofLp (θ - x).ofLp)
    rw [norm_smul, norm_smul, frobenius_norm_one, frobenius_norm_vecMulVec,
      Real.norm_of_nonneg (mul_nonneg hp0 (by positivity)),
      Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg hp0,
      abs_of_neg (by linarith : p - 2 < 0), abs_of_pos (by positivity)] at htri
    set r : ℝ := ‖θ - x‖
    have h1 : (1 + r ^ 2) ^ (p / 2 - 1) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (by linarith [sq_nonneg r]) (by linarith)
    have h2 : (1 + r ^ 2) ^ (p / 2 - 2) * r ^ 2 ≤ 1 := by
      have hpow : (1 + r ^ 2) ^ (p / 2 - 2) ≤ (1 + r ^ 2) ^ (-1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by linarith [sq_nonneg r]) (by linarith)
      calc (1 + r ^ 2) ^ (p / 2 - 2) * r ^ 2
          ≤ (1 + r ^ 2) ^ (-1 : ℝ) * r ^ 2 := mul_le_mul_of_nonneg_right hpow (sq_nonneg r)
        _ = r ^ 2 / (1 + r ^ 2) := by rw [Real.rpow_neg_one, inv_mul_eq_div]
        _ ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
    have ht1 : p * (1 + r ^ 2) ^ (p / 2 - 1) * Real.sqrt d ≤ p * Real.sqrt d :=
      (mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hp0 h1) (Real.sqrt_nonneg d))
    have ht2 : p * -(p - 2) * (1 + r ^ 2) ^ (p / 2 - 2) * r ^ 2 ≤ 2 * p := by
      have := mul_le_mul_of_nonneg_left h2 (mul_nonneg hp0 (by linarith : 0 ≤ 2 - p))
      nlinarith
    linarith

end LyapunovCalculus

/-! ### 2. Fractional Laplacian Generator and Lemma 17 -/

section FractionalLaplacianBound

/-- Infinitesimal generator $-\!(-\Delta)^{\alpha / 2}$ of the isotropic $\alpha$-stable Lévy
process matching Eq. (45) of `arXiv:2403.02051v2`. -/
def fracLaplacianGenerator {d : ℕ} (α : ℝ)
    (φ : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  -TauCeti.RealFracSobolev.fracLaplacianPointwise (α / 2) φ x

/-- Definitional unfolding for `fracLaplacianGenerator`. -/
theorem fracLaplacianGenerator_def {d : ℕ} (α : ℝ)
    (φ : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    fracLaplacianGenerator α φ x =
      -TauCeti.RealFracSobolev.fracLaplacianPointwise (α / 2) φ x := by rfl

/-- Symmetric second-difference integral representation of `fracLaplacianGenerator`. -/
theorem fracLaplacianGenerator_eq_integral {d : ℕ} (α : ℝ)
    (φ : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    fracLaplacianGenerator α φ x =
      (MeasureTheory.fractionalKernelConst d α / 2) *
        ∫ y : EuclideanSpace ℝ (Fin d),
          (φ (x + y) + φ (x - y) - 2 * φ x) / ‖y‖ ^ ((d : ℝ) + α) := by
  rw [fracLaplacianGenerator_def, TauCeti.RealFracSobolev.fracLaplacianPointwise_def,
    finrank_euclideanSpace_fin, show 2 * (α / 2) = α by ring, neg_mul, neg_neg]

private lemma setIntegral_neg_symm {d : ℕ} {S : Set (EuclideanSpace ℝ (Fin d))}
    (hS : (Neg.neg : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) ⁻¹' S = S)
    (g : EuclideanSpace ℝ (Fin d) → ℝ) :
    ∫ y in S, g (-y) = ∫ y in S, g y := by
  have hmp : MeasurePreserving (Neg.neg : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
      volume volume := Measure.measurePreserving_neg volume
  simpa [hS] using hmp.setIntegral_preimage_emb
    (MeasurableEquiv.neg (EuclideanSpace ℝ (Fin d))).measurableEmbedding g S

/-- Equivalence between `fracLaplacianGenerator` and the Taylor-compensated principal-value split
on $\{ \|y\| < 1 \}$ and $\{ \|y\| \ge 1 \}$ via $y \mapsto -y$ symmetry. -/
theorem fracLaplacianGenerator_eq_compensated {d : ℕ} (α : ℝ)
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} {x : EuclideanSpace ℝ (Fin d)}
    (hball : IntegrableOn
      (fun y ↦ (φ (x + y) - φ x - ⟪gradient φ x, y⟫) / ‖y‖ ^ ((d : ℝ) + α))
      (ball 0 1) volume)
    (hcompl : IntegrableOn
      (fun y ↦ (φ (x + y) - φ x) / ‖y‖ ^ ((d : ℝ) + α))
      (ball 0 1)ᶜ volume) :
    Integrable (fun y ↦ (φ (x + y) + φ (x - y) - 2 * φ x) / ‖y‖ ^ ((d : ℝ) + α)) volume ∧
      fracLaplacianGenerator α φ x =
        MeasureTheory.fractionalKernelConst d α *
          ((∫ y in ball 0 1,
              (φ (x + y) - φ x - ⟪gradient φ x, y⟫) / ‖y‖ ^ ((d : ℝ) + α)) +
            ∫ y in (ball 0 1)ᶜ, (φ (x + y) - φ x) / ‖y‖ ^ ((d : ℝ) + α)) := by
  let g₁ := fun y : EuclideanSpace ℝ (Fin d) ↦
    (φ (x + y) - φ x - ⟪gradient φ x, y⟫) / ‖y‖ ^ ((d : ℝ) + α)
  let g₂ := fun y : EuclideanSpace ℝ (Fin d) ↦ (φ (x + y) - φ x) / ‖y‖ ^ ((d : ℝ) + α)
  let D := fun y : EuclideanSpace ℝ (Fin d) ↦
    (φ (x + y) + φ (x - y) - 2 * φ x) / ‖y‖ ^ ((d : ℝ) + α)
  change IntegrableOn g₁ (ball 0 1) volume at hball
  change IntegrableOn g₂ (ball 0 1)ᶜ volume at hcompl
  have hmp : MeasurePreserving (Neg.neg : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
      volume volume := Measure.measurePreserving_neg volume
  have hemb := (MeasurableEquiv.neg (EuclideanSpace ℝ (Fin d))).measurableEmbedding
  have hpre_b : (Neg.neg : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) ⁻¹'
      ball 0 1 = ball 0 1 := by ext y; simp
  have hpre_c : (Neg.neg : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) ⁻¹'
      (ball 0 1)ᶜ = (ball 0 1)ᶜ := by ext y; simp
  have hball_neg : IntegrableOn (fun y ↦ g₁ (-y)) (ball 0 1) volume :=
    hpre_b ▸ (hmp.integrableOn_comp_preimage hemb).mpr hball
  have hcompl_neg : IntegrableOn (fun y ↦ g₂ (-y)) (ball 0 1)ᶜ volume :=
    hpre_c ▸ (hmp.integrableOn_comp_preimage hemb).mpr hcompl
  have hD_eq1 : D = fun y ↦ g₁ y + g₁ (-y) := funext fun y ↦ by
    simp only [D, g₁, ← sub_eq_add_neg x y, inner_neg_right, norm_neg, ← add_div]; congr 1; ring
  have hD_eq2 : D = fun y ↦ g₂ y + g₂ (-y) := funext fun y ↦ by
    simp only [D, g₂, ← sub_eq_add_neg x y, norm_neg, ← add_div]; congr 1; ring
  have hD_ball : IntegrableOn D (ball 0 1) volume := hD_eq1 ▸ hball.add hball_neg
  have hD_compl : IntegrableOn D (ball 0 1)ᶜ volume := hD_eq2 ▸ hcompl.add hcompl_neg
  refine ⟨by rw [← integrableOn_univ, ← union_compl_self (ball 0 1)]; exact hD_ball.union hD_compl,
    ?_⟩
  rw [fracLaplacianGenerator_eq_integral]
  change (MeasureTheory.fractionalKernelConst d α / 2) * ∫ y, D y = _
  rw [← setIntegral_univ, ← union_compl_self (ball (0 : EuclideanSpace ℝ (Fin d)) 1),
    setIntegral_union disjoint_compl_right isOpen_ball.isClosed_compl.measurableSet
      hD_ball hD_compl,
    show ∫ y in ball 0 1, D y = 2 * ∫ y in ball 0 1, g₁ y by
      rw [hD_eq1, integral_add hball hball_neg, setIntegral_neg_symm hpre_b, two_mul],
    show ∫ y in (ball 0 1)ᶜ, D y = 2 * ∫ y in (ball 0 1)ᶜ, g₂ y by
      rw [hD_eq2, integral_add hcompl hcompl_neg, setIntegral_neg_symm hpre_c, two_mul]]
  ring

private lemma rpow_add_le_add_rpow {a b q : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    (a + b) ^ q ≤ a ^ q + b ^ q := by
  rcases hq0.eq_or_lt with rfl | hqpos
  · simp
  rcases ha.eq_or_lt with rfl | hapos
  · simp [Real.zero_rpow hqpos.ne']
  rcases hb.eq_or_lt with rfl | hbpos
  · simp [Real.zero_rpow hqpos.ne']
  have hab : 0 < a + b := add_pos hapos hbpos
  have hsa : a / (a + b) ≤ (a / (a + b)) ^ q := by
    simpa using Real.rpow_le_rpow_of_exponent_ge (div_pos hapos hab)
      ((div_le_one hab).mpr (by linarith)) hq1
  have hsb : b / (a + b) ≤ (b / (a + b)) ^ q := by
    simpa using Real.rpow_le_rpow_of_exponent_ge (div_pos hbpos hab)
      ((div_le_one hab).mpr (by linarith)) hq1
  have hsum : 1 ≤ (a ^ q + b ^ q) / (a + b) ^ q := by
    calc (1 : ℝ) = a / (a + b) + b / (a + b) := by rw [← add_div, div_self hab.ne']
      _ ≤ (a / (a + b)) ^ q + (b / (a + b)) ^ q := add_le_add hsa hsb
      _ = (a ^ q + b ^ q) / (a + b) ^ q := by
          rw [Real.div_rpow ha hab.le, Real.div_rpow hb hab.le, add_div]
  exact (one_le_div (Real.rpow_pos_of_pos hab q)).mp hsum

private lemma abs_taylor2_lyapunovV_le {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) {p : ℝ}
    (hp1 : 1 ≤ p) (hp2 : p < 2) (θ y : EuclideanSpace ℝ (Fin d)) :
    |lyapunovV x p (θ + y) - lyapunovV x p θ - ⟪gradient (lyapunovV x p) θ, y⟫| ≤
      p * (Real.sqrt d + 2) * ‖y‖ ^ 2 := by
  let g : ℝ → ℝ := fun t ↦ lyapunovV x p (θ + t • y)
  let g' : ℝ → ℝ := fun t ↦ ⟪gradient (lyapunovV x p) (θ + t • y), y⟫
  let g'' : ℝ → ℝ := fun s ↦
    ∑ i : Fin d, ∑ j : Fin d, hessianLyapunovV x p (θ + s • y) i j * y i * y j
  have hg_deriv : ∀ t : ℝ, HasDerivAt g (g' t) t := hasDerivAt_lyapunovV_line x p θ y
  have hg'_deriv : ∀ s : ℝ, HasDerivAt g' (g'' s) s :=
    hasDerivAt_inner_gradient_lyapunovV_line x p θ y
  have hg'_cont : Continuous g' :=
    continuous_iff_continuousAt.mpr fun t ↦ (hg'_deriv t).continuousAt
  have hbase : Continuous (fun s : ℝ ↦ 1 + ‖θ + s • y - x‖ ^ 2) :=
    continuous_const.add (((continuous_const.add (continuous_id.smul continuous_const)).sub
      continuous_const).norm.pow 2)
  have hc₁ : Continuous (fun s : ℝ ↦ (1 + ‖θ + s • y - x‖ ^ 2) ^ (p / 2 - 1)) :=
    hbase.rpow_const fun _ ↦ Or.inl (by positivity)
  have hc₂ : Continuous (fun s : ℝ ↦ (1 + ‖θ + s • y - x‖ ^ 2) ^ (p / 2 - 2)) :=
    hbase.rpow_const fun _ ↦ Or.inl (by positivity)
  have hg''_cont : Continuous g'' := by
    have heq : g'' = fun s ↦ ∑ i : Fin d, ∑ j : Fin d,
        ((p * (1 + ‖θ + s • y - x‖ ^ 2) ^ (p / 2 - 1) * (1 : Matrix (Fin d) (Fin d) ℝ) i j +
          p * (p - 2) * (1 + ‖θ + s • y - x‖ ^ 2) ^ (p / 2 - 2) *
            ((θ.ofLp i + s * y.ofLp i - x.ofLp i) *
              (θ.ofLp j + s * y.ofLp j - x.ofLp j))) * y.ofLp i * y.ofLp j) := by
      ext s; dsimp only [g'']
      simp only [hessianLyapunovV_eq, Matrix.add_apply, Matrix.smul_apply, Matrix.vecMulVec_apply,
        PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    rw [heq]; fun_prop
  have hftc1 : lyapunovV x p (θ + y) - lyapunovV x p θ - ⟪gradient (lyapunovV x p) θ, y⟫ =
      ∫ r in (0 : ℝ)..1, (g' r - g' 0) := by
    rw [intervalIntegral.integral_sub (hg'_cont.intervalIntegrable 0 1) intervalIntegrable_const,
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ ↦ hg_deriv r)
        (hg'_cont.intervalIntegrable 0 1), intervalIntegral.integral_const]
    simp [g, g']
  rw [hftc1, ← Real.norm_eq_abs]
  calc ‖∫ r in (0 : ℝ)..1, (g' r - g' 0)‖
      ≤ ∫ r in (0 : ℝ)..1, ‖g' r - g' 0‖ :=
        intervalIntegral.norm_integral_le_integral_norm zero_le_one
    _ ≤ ∫ _ in (0 : ℝ)..1, p * (Real.sqrt d + 2) * ‖y‖ ^ 2 := by
        refine intervalIntegral.integral_mono_on zero_le_one
          ((hg'_cont.sub continuous_const).norm.intervalIntegrable 0 1)
          intervalIntegrable_const fun r hr ↦ ?_
        have hftc2 : g' r - g' 0 = ∫ s in (0 : ℝ)..r, g'' s :=
          (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hg'_deriv s)
            (hg''_cont.intervalIntegrable 0 r)).symm
        rw [hftc2]
        calc ‖∫ s in (0 : ℝ)..r, g'' s‖
            ≤ ∫ s in (0 : ℝ)..r, ‖g'' s‖ := intervalIntegral.norm_integral_le_integral_norm hr.1
          _ ≤ ∫ _ in (0 : ℝ)..r, p * (Real.sqrt d + 2) * ‖y‖ ^ 2 := by
              refine intervalIntegral.integral_mono_on hr.1
                (hg''_cont.norm.intervalIntegrable 0 r) intervalIntegrable_const fun s _ ↦ ?_
              rw [Real.norm_eq_abs]
              exact (abs_quadForm_le_frobenius_mul_sq _ y).trans
                (mul_le_mul_of_nonneg_right (lem_v_bounds x hp1 hp2 (θ + s • y)).2 (sq_nonneg ‖y‖))
          _ = r * (p * (Real.sqrt d + 2) * ‖y‖ ^ 2) := by simp; ring
          _ ≤ 1 * (p * (Real.sqrt d + 2) * ‖y‖ ^ 2) :=
              mul_le_mul_of_nonneg_right hr.2 (by positivity)
          _ = p * (Real.sqrt d + 2) * ‖y‖ ^ 2 := one_mul _
    _ = p * (Real.sqrt d + 2) * ‖y‖ ^ 2 := by simp

private lemma abs_taylor1_lyapunovV_le {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) {p : ℝ}
    (hp1 : 1 ≤ p) (hp2 : p < 2) (θ y : EuclideanSpace ℝ (Fin d)) :
    |lyapunovV x p (θ + y) - lyapunovV x p θ| ≤
      p * ‖θ - x‖ ^ (p - 1) * ‖y‖ + ‖y‖ ^ p := by
  have hp0 : 0 < p := by linarith
  let g : ℝ → ℝ := fun r ↦ lyapunovV x p (θ + r • y)
  let g' : ℝ → ℝ := fun r ↦ ⟪gradient (lyapunovV x p) (θ + r • y), y⟫
  have hg_deriv : ∀ r : ℝ, HasDerivAt g (g' r) r := hasDerivAt_lyapunovV_line x p θ y
  have hg'_cont : Continuous g' :=
    continuous_iff_continuousAt.mpr fun r ↦
      (hasDerivAt_inner_gradient_lyapunovV_line x p θ y r).continuousAt
  have hftc : lyapunovV x p (θ + y) - lyapunovV x p θ = ∫ r in (0 : ℝ)..1, g' r := by
    simpa [g] using (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ ↦ hg_deriv r)
      (hg'_cont.intervalIntegrable 0 1)).symm
  rw [hftc, ← Real.norm_eq_abs]
  have hr_cont : Continuous (fun r : ℝ ↦ p * ‖y‖ ^ p * r ^ (p - 1)) :=
    continuous_const.mul (continuous_id.rpow_const fun _ ↦ Or.inr (by linarith))
  have hr_int : IntervalIntegrable (fun r : ℝ ↦ p * ‖y‖ ^ p * r ^ (p - 1)) volume 0 1 :=
    hr_cont.intervalIntegrable 0 1
  calc ‖∫ r in (0 : ℝ)..1, g' r‖
      ≤ ∫ r in (0 : ℝ)..1, ‖g' r‖ := intervalIntegral.norm_integral_le_integral_norm zero_le_one
    _ ≤ ∫ r in (0 : ℝ)..1, (p * ‖θ - x‖ ^ (p - 1) * ‖y‖ + p * ‖y‖ ^ p * r ^ (p - 1)) := by
        refine intervalIntegral.integral_mono_on zero_le_one
          (hg'_cont.norm.intervalIntegrable 0 1) (intervalIntegrable_const.add hr_int) fun r hr ↦ ?_
        have hcs : ‖g' r‖ ≤ ‖gradient (lyapunovV x p) (θ + r • y)‖ * ‖y‖ := by
          rw [Real.norm_eq_abs]; exact abs_real_inner_le_norm _ _
        have hgrad := (lem_v_bounds x hp1 hp2 (θ + r • y)).1
        have htri : ‖θ + r • y - x‖ ≤ ‖θ - x‖ + r * ‖y‖ := by
          calc ‖θ + r • y - x‖ = ‖(θ - x) + r • y‖ := by congr 1; abel
            _ ≤ ‖θ - x‖ + ‖r • y‖ := norm_add_le _ _
            _ = ‖θ - x‖ + r * ‖y‖ := by rw [norm_smul, Real.norm_of_nonneg hr.1]
        have hrpow : ‖θ + r • y - x‖ ^ (p - 1) ≤
            ‖θ - x‖ ^ (p - 1) + r ^ (p - 1) * ‖y‖ ^ (p - 1) := by
          calc ‖θ + r • y - x‖ ^ (p - 1)
              ≤ (‖θ - x‖ + r * ‖y‖) ^ (p - 1) :=
                Real.rpow_le_rpow (norm_nonneg _) htri (by linarith)
            _ ≤ ‖θ - x‖ ^ (p - 1) + (r * ‖y‖) ^ (p - 1) :=
                rpow_add_le_add_rpow (norm_nonneg _) (mul_nonneg hr.1 (norm_nonneg _))
                  (by linarith) (by linarith)
            _ = ‖θ - x‖ ^ (p - 1) + r ^ (p - 1) * ‖y‖ ^ (p - 1) := by
                rw [Real.mul_rpow hr.1 (norm_nonneg _)]
        have hy_pow : ‖y‖ ^ (p - 1) * ‖y‖ = ‖y‖ ^ p := by
          rcases (norm_nonneg y).eq_or_lt with hy0 | hypos
          · rw [← hy0, mul_zero, Real.zero_rpow hp0.ne']
          · rw [← Real.rpow_add_one hypos.ne', sub_add_cancel]
        calc ‖g' r‖ ≤ (p * ‖θ + r • y - x‖ ^ (p - 1)) * ‖y‖ :=
              hcs.trans (mul_le_mul_of_nonneg_right hgrad (norm_nonneg y))
          _ ≤ (p * (‖θ - x‖ ^ (p - 1) + r ^ (p - 1) * ‖y‖ ^ (p - 1))) * ‖y‖ := by gcongr
          _ = p * ‖θ - x‖ ^ (p - 1) * ‖y‖ + p * (‖y‖ ^ (p - 1) * ‖y‖) * r ^ (p - 1) := by ring
          _ = p * ‖θ - x‖ ^ (p - 1) * ‖y‖ + p * ‖y‖ ^ p * r ^ (p - 1) := by rw [hy_pow]
    _ = p * ‖θ - x‖ ^ (p - 1) * ‖y‖ + ‖y‖ ^ p := by
        rw [intervalIntegral.integral_add intervalIntegrable_const hr_int,
          intervalIntegral.integral_const, intervalIntegral.integral_const_mul,
          integral_rpow (Or.inl (by linarith : -1 < p - 1))]
        simp only [sub_zero, one_smul, sub_add_cancel, Real.one_rpow,
          Real.zero_rpow hp0.ne', div_eq_mul_inv]
        field_simp [hp0.ne']

private lemma integrableOn_and_integral_norm_rpow_compl_ball {d : ℕ} (hd : 1 ≤ d) {s : ℝ}
    (hs : s < -(d : ℝ)) :
    IntegrableOn (fun y : EuclideanSpace ℝ (Fin d) ↦ ‖y‖ ^ s) (ball 0 1)ᶜ volume ∧
      ∫ y in (ball (0 : EuclideanSpace ℝ (Fin d)) 1)ᶜ, ‖y‖ ^ s =
        (d : ℝ) * volume.real (ball (0 : EuclideanSpace ℝ (Fin d)) 1) / (-((d : ℝ) + s)) := by
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  have : Nontrivial (EuclideanSpace ℝ (Fin d)) := inferInstance
  let f : ℝ → ℝ := (Ici (1 : ℝ)).indicator (fun r ↦ r ^ s)
  have hnorm : (fun y : EuclideanSpace ℝ (Fin d) ↦ f ‖y‖) =
      (ball (0 : EuclideanSpace ℝ (Fin d)) 1)ᶜ.indicator (fun y ↦ ‖y‖ ^ s) := by
    ext y; simp [f, Set.indicator, mem_ball, not_lt]
  have heq : EqOn (fun r : ℝ ↦ r ^ (d - 1) • f r)
      ((Ici (1 : ℝ)).indicator (fun r ↦ r ^ ((d : ℝ) - 1 + s))) (Ioi 0) := fun r hr ↦ by
    have hr0 : 0 < r := hr
    by_cases h1 : 1 ≤ r
    · simp only [f, indicator_of_mem (show r ∈ Ici (1 : ℝ) from h1), smul_eq_mul]
      rw [← Real.rpow_natCast, Nat.cast_sub hd, Nat.cast_one, ← Real.rpow_add hr0]
    · simp [f, show r ∉ Ici (1 : ℝ) from h1]
  have hae : ((Ici (1 : ℝ)).indicator (fun r ↦ r ^ ((d : ℝ) - 1 + s))) =ᵐ[volume]
      (Ioi (1 : ℝ)).indicator (fun r ↦ r ^ ((d : ℝ) - 1 + s)) :=
    indicator_ae_eq_of_ae_eq_set Ioi_ae_eq_Ici.symm
  have hrad_int : IntegrableOn (fun r : ℝ ↦ r ^ (d - 1) • f r) (Ioi 0) volume := by
    rw [integrableOn_congr_fun heq measurableSet_Ioi]
    have hsupp : Function.support
        ((Ici (1 : ℝ)).indicator (fun r ↦ r ^ ((d : ℝ) - 1 + s))) ⊆ Ioi 0 :=
      support_indicator_subset.trans fun r hr ↦ zero_lt_one.trans_le hr
    rw [integrableOn_iff_integrable_of_support_subset hsupp, integrable_congr hae,
      integrable_indicator_iff measurableSet_Ioi]
    exact (integrableOn_Ioi_rpow_iff zero_lt_one).mpr (by linarith)
  have hint_compl : IntegrableOn (fun y : EuclideanSpace ℝ (Fin d) ↦ ‖y‖ ^ s)
      (ball 0 1)ᶜ volume := by
    have h1 := (integrable_fun_norm_addHaar (volume : Measure (EuclideanSpace ℝ (Fin d)))
      (f := f)).mpr
    rw [finrank_euclideanSpace_fin] at h1
    have h2 := h1 hrad_int
    rwa [hnorm, integrable_indicator_iff isOpen_ball.isClosed_compl.measurableSet] at h2
  refine ⟨hint_compl, ?_⟩
  rw [← integral_indicator isOpen_ball.isClosed_compl.measurableSet, ← hnorm,
    integral_fun_norm_addHaar, finrank_euclideanSpace_fin,
    setIntegral_congr_fun measurableSet_Ioi heq,
    setIntegral_congr_ae measurableSet_Ioi (hae.mono fun r hr _ ↦ hr),
    setIntegral_indicator measurableSet_Ioi, inter_eq_right.mpr (Ioi_subset_Ioi zero_le_one),
    integral_Ioi_rpow_of_lt (by linarith : (d : ℝ) - 1 + s < -1) zero_lt_one]
  simp only [nsmul_eq_mul, smul_eq_mul, Real.one_rpow]
  rw [show (d : ℝ) - 1 + s + 1 = (d : ℝ) + s by ring]
  have hden : (d : ℝ) + s ≠ 0 := by linarith
  field_simp [hden]

private lemma sphere_area_euclidean {d : ℕ} (hd : 1 ≤ d) :
    (d : ℝ) * (volume : Measure (EuclideanSpace ℝ (Fin d))).real (ball 0 1) =
      2 * Real.pi ^ ((d : ℝ) / 2) / Real.Gamma ((d : ℝ) / 2) := by
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  have hdpos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  rw [Measure.real, EuclideanSpace.volume_ball]
  simp only [Fintype.card_fin, ENNReal.ofReal_one, one_pow, one_mul]
  have hnn : 0 ≤ Real.sqrt Real.pi ^ d / Real.Gamma ((d : ℝ) / 2 + 1) := by
    have := Real.Gamma_pos_of_pos (by positivity : 0 < (d : ℝ) / 2 + 1); positivity
  rw [ENNReal.toReal_ofReal hnn, Real.Gamma_add_one (by positivity : (d : ℝ) / 2 ≠ 0)]
  have hpi : Real.sqrt Real.pi ^ d = Real.pi ^ ((d : ℝ) / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul Real.pi_pos.le,
      show (1 / 2 : ℝ) * d = (d : ℝ) / 2 by ring]
  rw [hpi]
  field_simp [hdpos.ne', (Real.Gamma_pos_of_pos (half_pos hdpos)).ne']

private lemma compensated_bounds_lyapunovV {d : ℕ} (hd : 1 ≤ d) {α p : ℝ}
    (hα1 : 1 < α) (hα2 : α < 2) (hp1 : 1 ≤ p) (hpα : p < α)
    (x θ : EuclideanSpace ℝ (Fin d)) :
    let g₁ := fun y : EuclideanSpace ℝ (Fin d) ↦
      (lyapunovV x p (θ + y) - lyapunovV x p θ -
        ⟪gradient (lyapunovV x p) θ, y⟫) / ‖y‖ ^ ((d : ℝ) + α)
    let g₂ := fun y : EuclideanSpace ℝ (Fin d) ↦
      (lyapunovV x p (θ + y) - lyapunovV x p θ) / ‖y‖ ^ ((d : ℝ) + α)
    let sd := 2 * Real.pi ^ ((d : ℝ) / 2) / Real.Gamma ((d : ℝ) / 2)
    IntegrableOn g₁ (ball 0 1) volume ∧ IntegrableOn g₂ (ball 0 1)ᶜ volume ∧
      ‖∫ y in ball 0 1, g₁ y‖ ≤ sd * (p * (Real.sqrt d + 2) / (2 - α)) ∧
      ‖∫ y in (ball 0 1)ᶜ, g₂ y‖ ≤ sd * (p / (α - 1) * ‖θ - x‖ ^ (p - 1) + 1 / (α - p)) := by
  intro g₁ g₂ sd
  have hp2 : p < 2 := hpα.trans hα2
  have hm₁ : Measurable g₁ :=
    ((((continuous_lyapunovV x p).comp (continuous_const.add continuous_id)).sub
      continuous_const).sub (continuous_const.inner continuous_id)).measurable.div
      (measurable_norm.pow_const _)
  have hm₂ : Measurable g₂ :=
    (((continuous_lyapunovV x p).comp (continuous_const.add continuous_id)).sub
      continuous_const).measurable.div (measurable_norm.pow_const _)
  have hdom₁ : IntegrableOn
      (fun y : EuclideanSpace ℝ (Fin d) ↦ p * (Real.sqrt d + 2) * ‖y‖ ^ (2 - (d : ℝ) - α))
      (ball 0 1) volume :=
    (TauCeti.integrableOn_norm_rpow_ball (E := EuclideanSpace ℝ (Fin d))
      (by rw [finrank_euclideanSpace_fin]; linarith)).const_mul _
  have hpt₁ : ∀ y : EuclideanSpace ℝ (Fin d),
      ‖g₁ y‖ ≤ p * (Real.sqrt d + 2) * ‖y‖ ^ (2 - (d : ℝ) - α) := fun y ↦ by
    rcases eq_or_ne y 0 with rfl | hy0
    · simp only [g₁, add_zero, sub_self, inner_zero_right, norm_zero,
        Real.zero_rpow (by positivity : (d : ℝ) + α ≠ 0), div_zero]
      positivity
    · have hnp : 0 < ‖y‖ := norm_pos_iff.mpr hy0
      rw [Real.norm_eq_abs, abs_div, abs_of_pos (Real.rpow_pos_of_pos hnp _)]
      calc |lyapunovV x p (θ + y) - lyapunovV x p θ - ⟪gradient (lyapunovV x p) θ, y⟫| /
              ‖y‖ ^ ((d : ℝ) + α)
          ≤ (p * (Real.sqrt d + 2) * ‖y‖ ^ 2) / ‖y‖ ^ ((d : ℝ) + α) := by
            gcongr; exact abs_taylor2_lyapunovV_le x hp1 hp2 θ y
        _ = p * (Real.sqrt d + 2) * ‖y‖ ^ (2 - (d : ℝ) - α) := by
            rw [mul_div_assoc, ← Real.rpow_natCast ‖y‖ 2, ← Real.rpow_sub hnp]
            congr 2; push_cast; ring
  have hg₁_int : IntegrableOn g₁ (ball 0 1) volume :=
    hdom₁.mono' hm₁.aestronglyMeasurable.restrict (ae_of_all _ hpt₁)
  obtain ⟨hc1_int, hc1_val⟩ := integrableOn_and_integral_norm_rpow_compl_ball (d := d) hd
    (s := 1 - (d : ℝ) - α) (by linarith)
  obtain ⟨hc2_int, hc2_val⟩ := integrableOn_and_integral_norm_rpow_compl_ball (d := d) hd
    (s := p - (d : ℝ) - α) (by linarith)
  have hdom₂ : IntegrableOn
      (fun y : EuclideanSpace ℝ (Fin d) ↦
        p * ‖θ - x‖ ^ (p - 1) * ‖y‖ ^ (1 - (d : ℝ) - α) + ‖y‖ ^ (p - (d : ℝ) - α))
      (ball 0 1)ᶜ volume := (hc1_int.const_mul _).add hc2_int
  have hpt₂ : ∀ y ∈ (ball (0 : EuclideanSpace ℝ (Fin d)) 1)ᶜ,
      ‖g₂ y‖ ≤ p * ‖θ - x‖ ^ (p - 1) * ‖y‖ ^ (1 - (d : ℝ) - α) +
        ‖y‖ ^ (p - (d : ℝ) - α) := fun y hy ↦ by
    have hy1 : 1 ≤ ‖y‖ := by simpa [mem_ball, not_lt] using hy
    have hnp : 0 < ‖y‖ := zero_lt_one.trans_le hy1
    have he1 : 1 - ((d : ℝ) + α) = 1 - (d : ℝ) - α := by ring
    have he2 : p - ((d : ℝ) + α) = p - (d : ℝ) - α := by ring
    rw [Real.norm_eq_abs, abs_div, abs_of_pos (Real.rpow_pos_of_pos hnp _)]
    calc |lyapunovV x p (θ + y) - lyapunovV x p θ| / ‖y‖ ^ ((d : ℝ) + α)
        ≤ (p * ‖θ - x‖ ^ (p - 1) * ‖y‖ + ‖y‖ ^ p) / ‖y‖ ^ ((d : ℝ) + α) := by
          gcongr; exact abs_taylor1_lyapunovV_le x hp1 hp2 θ y
      _ = p * ‖θ - x‖ ^ (p - 1) * (‖y‖ ^ (1 : ℝ) / ‖y‖ ^ ((d : ℝ) + α)) +
            ‖y‖ ^ p / ‖y‖ ^ ((d : ℝ) + α) := by
          rw [add_div, mul_div_assoc, Real.rpow_one]
      _ = p * ‖θ - x‖ ^ (p - 1) * ‖y‖ ^ (1 - (d : ℝ) - α) + ‖y‖ ^ (p - (d : ℝ) - α) := by
          rw [← Real.rpow_sub hnp, ← Real.rpow_sub hnp, he1, he2]
  have hg₂_int : IntegrableOn g₂ (ball 0 1)ᶜ volume :=
    hdom₂.mono' hm₂.aestronglyMeasurable.restrict
      ((ae_restrict_iff' isOpen_ball.isClosed_compl.measurableSet).mpr (ae_of_all _ hpt₂))
  refine ⟨hg₁_int, hg₂_int, ?_, ?_⟩
  · calc ‖∫ y in ball 0 1, g₁ y‖
        ≤ ∫ y in ball 0 1, ‖g₁ y‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ y in ball 0 1, p * (Real.sqrt d + 2) * ‖y‖ ^ (2 - (d : ℝ) - α) :=
          integral_mono hg₁_int.norm hdom₁ hpt₁
      _ = sd * (p * (Real.sqrt d + 2) / (2 - α)) := by
          rw [integral_const_mul,
            TauCeti.integral_norm_rpow_ball (by rw [finrank_euclideanSpace_fin]; linarith)
              zero_le_one, finrank_euclideanSpace_fin, sphere_area_euclidean hd,
            show (d : ℝ) + (2 - (d : ℝ) - α) = 2 - α by ring, Real.one_rpow]
          dsimp only [sd]; ring
  · calc ‖∫ y in (ball 0 1)ᶜ, g₂ y‖
        ≤ ∫ y in (ball 0 1)ᶜ, ‖g₂ y‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ y in (ball 0 1)ᶜ,
            (p * ‖θ - x‖ ^ (p - 1) * ‖y‖ ^ (1 - (d : ℝ) - α) + ‖y‖ ^ (p - (d : ℝ) - α)) :=
          setIntegral_mono_on hg₂_int.norm hdom₂ isOpen_ball.isClosed_compl.measurableSet hpt₂
      _ = sd * (p / (α - 1) * ‖θ - x‖ ^ (p - 1) + 1 / (α - p)) := by
          rw [integral_add (hc1_int.const_mul _) hc2_int, integral_const_mul,
            hc1_val, hc2_val, sphere_area_euclidean hd,
            show -((d : ℝ) + (1 - (d : ℝ) - α)) = α - 1 by ring,
            show -((d : ℝ) + (p - (d : ℝ) - α)) = α - p by ring]
          dsimp only [sd]; ring

/-- Lebesgue integrability of the symmetric second-difference kernel for `lyapunovV x p` when
$d \ge 1$, $1 < \alpha < 2$, and $1 \le p < \alpha$. -/
theorem integrable_second_diff_lyapunovV {d : ℕ} (hd : 1 ≤ d) {α p : ℝ}
    (hα1 : 1 < α) (hα2 : α < 2) (hp1 : 1 ≤ p) (hpα : p < α)
    (x θ : EuclideanSpace ℝ (Fin d)) :
    Integrable (fun y : EuclideanSpace ℝ (Fin d) ↦
      (lyapunovV x p (θ + y) + lyapunovV x p (θ - y) - 2 * lyapunovV x p θ) /
        ‖y‖ ^ ((d : ℝ) + α)) volume := by
  obtain ⟨hb, hc, -, -⟩ := compensated_bounds_lyapunovV hd hα1 hα2 hp1 hpα x θ
  exact (fracLaplacianGenerator_eq_compensated α hb hc).1

/-- Fractional Laplacian constant $\mathsf{C} = C_{d,\alpha} \mathsf{s}_d =
\alpha 2^\alpha \Gamma((d + \alpha) / 2) / (\Gamma(1 - \alpha / 2) \Gamma(d / 2))$ from line 1178
of `arXiv:2403.02051v2`. -/
def fracLapConst (d : ℕ) (α : ℝ) : ℝ :=
  α * (2 : ℝ) ^ α * Real.Gamma (((d : ℝ) + α) / 2) /
    (Real.Gamma (1 - α / 2) * Real.Gamma ((d : ℝ) / 2))

/-- Definitional unfolding for `fracLapConst`. -/
theorem fracLapConst_def (d : ℕ) (α : ℝ) :
    fracLapConst d α =
      α * (2 : ℝ) ^ α * Real.Gamma (((d : ℝ) + α) / 2) /
        (Real.Gamma (1 - α / 2) * Real.Gamma ((d : ℝ) / 2)) := by rfl

/-- Positivity of `fracLapConst d α` for $d \ge 1$ and $0 < \alpha < 2$. -/
theorem fracLapConst_pos {d : ℕ} (hd : 1 ≤ d) {α : ℝ} (hα0 : 0 < α) (hα2 : α < 2) :
    0 < fracLapConst d α := by
  have hdpos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  rw [fracLapConst_def]
  have := Real.Gamma_pos_of_pos (by positivity : 0 < ((d : ℝ) + α) / 2)
  have := Real.Gamma_pos_of_pos (by linarith : 0 < 1 - α / 2)
  have := Real.Gamma_pos_of_pos (half_pos hdpos)
  positivity

/-- Exact factorization $\mathsf{C} = C_{d, \alpha} \cdot \mathsf{s}_d$ (`main.tex` line 1215). -/
theorem fracLapConst_eq {d : ℕ} (hd : 1 ≤ d) (α : ℝ) :
    fracLapConst d α =
      MeasureTheory.fractionalKernelConst d α *
        (2 * Real.pi ^ ((d : ℝ) / 2) / Real.Gamma ((d : ℝ) / 2)) := by
  have hG2 : Real.Gamma ((d : ℝ) / 2) ≠ 0 :=
    (Real.Gamma_pos_of_pos (half_pos (Nat.cast_pos.mpr hd))).ne'
  have hpi : Real.pi ^ ((d : ℝ) / 2) ≠ 0 := (Real.rpow_pos_of_pos Real.pi_pos _).ne'
  rw [fracLapConst_def, MeasureTheory.fractionalKernelConst_def,
    show (2 : ℝ) ^ α = (2 : ℝ) ^ (α - 1) * 2 by
      rw [← Real.rpow_add_one two_pos.ne', sub_add_cancel]]
  by_cases hG1 : Real.Gamma (1 - α / 2) = 0
  · simp [hG1]
  field_simp [hpi, hG1, hG2]

/-- **Lemma 17** of `arXiv:2403.02051v2`: for $d \ge 1$,
$\alpha \in (1, 2)$, $p \in [1, \alpha)$, and $x, \theta \in \mathbb{R}^d$,
$|(-\Delta)^{\alpha/2} V_p(\theta)| \le \mathsf{C} \left(\frac{p(\sqrt{d} + 2)}{2 - \alpha} +
\frac{p}{\alpha - 1} \|\theta - x\|^{p - 1} + \frac{1}{\alpha - p}\right)$. -/
theorem lem_fraclap {d : ℕ} (hd : 1 ≤ d) {α p : ℝ}
    (hα1 : 1 < α) (hα2 : α < 2) (hp1 : 1 ≤ p) (hpα : p < α)
    (x θ : EuclideanSpace ℝ (Fin d)) :
    |fracLaplacianGenerator α (lyapunovV x p) θ| ≤
      fracLapConst d α *
        (p * (Real.sqrt d + 2) / (2 - α) +
          p / (α - 1) * ‖θ - x‖ ^ (p - 1) + 1 / (α - p)) := by
  obtain ⟨hb, hc, hle_b, hle_c⟩ := compensated_bounds_lyapunovV hd hα1 hα2 hp1 hpα x θ
  have hrep := (fracLaplacianGenerator_eq_compensated α hb hc).2
  have hc_pos : 0 < MeasureTheory.fractionalKernelConst d α :=
    MeasureTheory.fractionalKernelConst_pos d (by linarith) hα2
  rw [hrep, abs_mul, abs_of_pos hc_pos, fracLapConst_eq hd α, ← Real.norm_eq_abs]
  have hsum := (norm_add_le _ _).trans (add_le_add hle_b hle_c)
  exact (mul_le_mul_of_nonneg_left hsum hc_pos.le).trans_eq (by ring)

end FractionalLaplacianBound

end Papers.arxiv_2403_02051

end
